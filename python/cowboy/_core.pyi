from typing import Self, final

@final
class Algebra:
    """The geometric algebra Cl(p,q,r): the null axis first, then the positive and the negative ones."""

    def __new__(cls, p: int, q: int = 0, r: int = 0) -> Self: ...
    @property
    def num_axes(self) -> int:
        """The number of axes, p + q + r."""

    @property
    def num_blades(self) -> int:
        """The number of basis blades, which is the length of a dense multivector."""

    def blade_product(self, /, a: int, b: int) -> tuple[int, int]:
        """The product of two basis blades, as the resulting blade and its coefficient: -1, 0 or 1.

        A blade is a mask: bit i set means that axis i is a factor, in ascending bit order.
        """
