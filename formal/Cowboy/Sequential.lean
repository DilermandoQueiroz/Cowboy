module

public import Cowboy.Blade
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# One pass over the axes

The coefficient of the blade product as a product over axes in increasing order, where each
factor needs only the two bits of that axis and the parity of the lower bits of `b`. This is
the form that the Rust loop computes.
-/

@[expose] public section

namespace Cowboy

open Finset

variable {n : ℕ} {R : Type*} [CommRing R]

attribute [-simp] BitVec.getLsbD_eq_getElem

/-- Parity of the bits of `b` below `k`. -/
def oddBelow (b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => oddBelow b k ^^ b k

/-- Factor contributed by axis `i`. -/
def axisFactor (G : ℕ → R) (a b : ℕ → Bool) (i : ℕ) : R :=
  if a i then (if oddBelow b i then -1 else 1) * (if b i then G i else 1) else 1

theorem prod_lt_eq_oddBelow (b : ℕ → Bool) (k : ℕ) (hk : k ≤ n) :
    (∏ j : Fin n, if (j : ℕ) < k ∧ b j then (-1 : R) else 1) =
      if oddBelow b k then -1 else 1 := by
  induction k with
  | zero => simp [oddBelow]
  | succ k ih =>
    have hkn : k < n := hk
    have hsplit : ∀ j : Fin n, (if (j : ℕ) < k + 1 ∧ b j then (-1 : R) else 1) =
        (if (j : ℕ) < k ∧ b j then -1 else 1) * (if j = ⟨k, hkn⟩ then
          (if b k then -1 else 1) else 1) := by
      intro j
      by_cases h : j = ⟨k, hkn⟩
      · subst h; simp
      · have h' : (j : ℕ) ≠ k := fun e => h (Fin.ext e)
        have : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
        simp [h, this]
    simp only [hsplit]
    rw [prod_mul_distrib, ih hkn.le, prod_ite_eq' univ]
    cases h1 : oddBelow b k <;> cases h2 : b k <;> simp [oddBelow, h1, h2]

/-- The coefficient as a single pass over the axes. Only the bits below `n` of `a` and `b` matter. -/
theorem coeff_eq_prod_axisFactor (G : ℕ → R) {x y : BitVec n} {a b : ℕ → Bool}
    (ha : ∀ i < n, x.getLsbD i = a i) (hb : ∀ i < n, y.getLsbD i = b i) :
    coeff (fun i : Fin n => G i) x y = ∏ i ∈ range n, axisFactor G a b i := by
  rw [← Fin.prod_univ_eq_prod_range, coeff, sign_eq_prod, metricFactor, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [axisFactor, ← prod_lt_eq_oddBelow (n := n) b i i.2.le]
  cases h : a i <;> simp [ha, hb, h]

end Cowboy
