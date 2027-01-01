# Cowboy

Cowboy is becoming a geometric algebra library for deep learning, built for GPUs and for training.
[PyTorch](https://pytorch.org) will be the only library it requires. Cowboy will add what PyTorch does
not have: the products of geometric algebra, with gradients.

**It is under construction.** There is no release to install, and no tensor or GPU code yet. What
exists is a small Rust core that computes the products, involutions, complements and inverses, as a
reference for correctness, a Python package that gives the product of two basis blades from that core, and
Lean proofs about the geometric product. The proofs cover the mathematics. In the Rust code, only the function that computes the signs is
proved through translation. Nothing has been benchmarked, so this page makes no claim about speed.

## What is here

| Path | Content |
|---|---|
| [docs/conventions.md](docs/conventions.md) | What each operation means: axis order, signs, products, duality, inverses |
| [crates/cowboy-core/](crates/cowboy-core/) | The Rust core: the products, involutions, duality and inverses, tested in Cl(3,0) and the other algebras it accepts |
| [python/](python/cowboy/) | The Python package, imported as `cowboy`: an algebra, its size and the product of two basis blades |
| [formal/](formal/README.md) | Lean proofs about the geometric product, and what they do not cover |
| [legacy/](legacy/) | The original 2021 library, unchanged |

## Where it comes from

Cowboy was the first library written by Dilermando Queiroz. He made it in 2021, in Python, to support
his undergraduate research on the molecular distance geometry problem: finding the shape of a molecule
from some of the distances between its atoms.

That version is kept as it was. The files are in [legacy/](legacy/), with
[notes](legacy/NOTES.md) on what it got right and where it fails, and the tag
[`legacy-2021`](https://github.com/DilermandoQueiroz/Cowboy/tree/legacy-2021) marks the repository
before the restructuring. Its [README](legacy/README.md) and
[example notebook](legacy/exemplo.ipynb) are in Portuguese.

## License

[MIT](LICENSE.txt)
