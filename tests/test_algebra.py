import inspect
import json
from pathlib import Path

import cowboy
import pytest
from cowboy import Algebra

CASES = json.loads((Path(__file__).parent / "data/regression-cases.json").read_text())
PRODUCTS = [case for case in CASES["cases"] if case["op"] == "gp"]


def sort_axes(metric, a, b):
    """The product of blades a and b from the defining relations: swap axes, then square them."""
    word = [i for mask in (a, b) for i in range(len(metric)) if mask >> i & 1]
    coefficient = 1
    k = 1
    while k < len(word):
        if word[k - 1] < word[k]:
            k += 1
            continue
        if word[k - 1] == word[k]:
            coefficient *= metric[word[k]]
            del word[k - 1 : k + 1]
        else:
            word[k - 1], word[k] = word[k], word[k - 1]
            coefficient = -coefficient
        k = max(k - 1, 1)
    return sum(1 << i for i in word), coefficient


@pytest.mark.parametrize(
    ("signature", "metric"),
    [
        ((0,), []),
        ((3,), [1, 1, 1]),
        ((3, 0, 1), [0, 1, 1, 1]),
        ((4, 1), [1, 1, 1, 1, -1]),
        ((1, 2, 1), [0, 1, -1, -1]),
    ],
)
def test_blade_products_match_sorting_the_axes(signature, metric):
    algebra = Algebra(*signature)
    assert algebra.num_axes == len(metric)
    assert algebra.num_blades == 2 ** len(metric)
    for a in range(algebra.num_blades):
        for b in range(algebra.num_blades):
            assert algebra.blade_product(a, b) == sort_axes(metric, a, b), (a, b)


def test_there_are_regression_cases():
    assert len(PRODUCTS) == 17


@pytest.mark.parametrize("case", PRODUCTS, ids=lambda case: case["id"])
def test_regression_cases_pass(case):
    signature = CASES["algebras"][case["algebra"]]
    algebra = Algebra(p=signature["p"], q=signature["q"], r=signature["r"])
    x, y = case["args"]
    result = {}
    for a, left in x.items():
        for b, right in y.items():
            blade, coefficient = algebra.blade_product(int(a), int(b))
            result[str(blade)] = result.get(str(blade), 0) + coefficient * left * right
    assert {blade: c for blade, c in result.items() if c} == case["expected"]


@pytest.mark.parametrize(
    ("signature", "message"),
    [
        ((6,), "at most 5 axes"),
        ((3, 3), "at most 5 axes"),
        ((2**32 - 1, 2**32 - 1), "at most 5 axes"),
        ((3, 0, 2), "at most one null axis"),
        ((2**64,), "expected an integer from 0 to 4294967295"),
        ((-1,), "expected an integer from 0 to 4294967295"),
        ((3, -1), "expected an integer from 0 to 4294967295"),
        ((3, 0, -1), "expected an integer from 0 to 4294967295"),
    ],
)
def test_an_unsupported_signature_is_an_error(signature, message):
    with pytest.raises(ValueError, match=message):
        Algebra(*signature)


@pytest.mark.parametrize(
    ("mask", "message"),
    [
        (8, "names an axis that the algebra does not have"),
        (2**32 - 1, "names an axis that the algebra does not have"),
        (2**32, "expected an integer from 0 to 4294967295"),
        (-1, "expected an integer from 0 to 4294967295"),
        (-(2**64), "expected an integer from 0 to 4294967295"),
    ],
)
def test_a_mask_outside_the_algebra_is_an_error(mask, message):
    algebra = Algebra(3)
    for a, b in [(mask, 0), (0, mask)]:
        with pytest.raises(ValueError, match=message):
            algebra.blade_product(a, b)


def test_a_value_that_is_not_an_integer_is_an_error():
    for signature in [(3.0,), ("3",), (3, None)]:
        with pytest.raises(TypeError):
            Algebra(*signature)
    with pytest.raises(TypeError):
        Algebra(3).blade_product(1.0, 1)


def describe(owner):
    """The public API of a class, without its types."""
    members = {"": owner} | {k: v for k, v in vars(owner).items() if not k.startswith("_")}
    described = {}
    for name, member in members.items():
        parameters = inspect.signature(member).parameters.values() if callable(member) else ()
        described[name] = (
            [(parameter.name, parameter.default) for parameter in parameters],
            inspect.isdatadescriptor(member),
            inspect.getdoc(member),
        )
    return described


def test_the_stub_describes_the_module():
    stub = {}
    source = (Path(cowboy.__file__).parent / "_core.pyi").read_text()
    exec("from __future__ import annotations\n" + source, stub)
    assert describe(stub["Algebra"]) == describe(Algebra)
