# Notes on the 2021 version

This folder holds the original Cowboy, unchanged: the library ([cowboy.py](cowboy.py)), an example
([exemplo.ipynb](exemplo.ipynb)) and the Portuguese [README](README.md). Only this file is new. The code
is kept as a record, so its defects are described here and not fixed.

The library follows the book *Álgebra Geométrica e Aplicações*, by Fernandes, Lavor and Oliveira
(SBMAC, 2017). The notebook uses conformal geometric algebra on a step of the molecular distance geometry
problem: placing the fifth atom from its distances to the earlier ones.

## What it got right

The algebra. In January 2027 we compared it with independent implementations on every pair of basis
blades, in Cl(3,0), in Cl(4,1) and with a null axis. These all matched:

- the geometric, outer and scalar products;
- the left and right contractions;
- reversion and grade involution.

Its bitmask representation of blades and its sign rule are the ones the new Cowboy
[keeps](../docs/conventions.md).

The notebook still runs, with Python 3.12 instead of 3.7, and prints exactly the output stored in 2021.
The eight points it extracts lie at the intended distances, within floating-point error.

## Known defects

They are in the layers around the products. The ones most likely to give a wrong result:

| Where | What happens |
|---|---|
| `/` | Inverts the divisor twice: `MultiVetor(6) / MultiVetor(2)` gives 12 |
| `-` with a number | `5 - e1` gives `-5 + e1`, and `e1 - 5` raises an error |
| `dual`, `produto_vetorial` | The size of the space is taken from the highest grade present, so `e1 x e2` gives 1 and not e3 |
| `produto_regressivo` | Right only in three dimensions |
| `inverso` | Wrong when `x ~x` is not a scalar, as for `2 + e1`, and gives an answer for some elements with no inverse |
| Metric | The default is Cl(4,1), although a docstring says Cl(3,0). Operators cannot use another one. |
| `rotor` | Does not check that the blade is a unit blade, and turns opposite to the usual direction |
| `angulo` | Always raises an error |

One of them reaches the notebook: its last cell computes `z_5` with `dual` and gets 0, where the correct
result is a line. The cell prints nothing, so this was easy to miss. The notebook also divides with `/`,
but only by -1, and correcting the division changes none of its printed numbers.

## Running the notebook

Open `exemplo.ipynb` in Jupyter from this folder. It imports `cowboy.py` from the same folder and needs
only the Python standard library.
