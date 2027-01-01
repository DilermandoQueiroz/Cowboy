module

public import Mathlib.Data.BitVec
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination

/-!
# Product of basis blades over bitmasks

Axis `i : Fin n` is bit `i` of a mask. The mask `m` stands for the product of the
generators of its set bits in increasing axis order. The metric `g i` is the square of
generator `i`. The results hold for any commutative ring and any metric entries; the
signature `{1, -1, 0}` is the special case used by Cowboy.
-/

@[expose] public section

namespace Cowboy

open Finset

variable {n : ℕ} {R : Type*} [CommRing R]

attribute [-simp] BitVec.getLsbD_eq_getElem

/-- Transpositions needed to sort the generators of `a` followed by those of `b`:
pairs of a generator `i` of `a` and a generator `j` of `b` with `j < i`. -/
def swaps (a b : BitVec n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if j < i ∧ a.getLsbD i ∧ b.getLsbD j then 1 else 0

/-- Product of the metric entries of the axes set in `m`. -/
def metricFactor (g : Fin n → R) (m : BitVec n) : R :=
  ∏ i : Fin n, if m.getLsbD i then g i else 1

/-- Coefficient of the product of blades `a` and `b`. -/
def coeff (g : Fin n → R) (a b : BitVec n) : R :=
  (-1) ^ swaps a b * metricFactor g (a &&& b)

/-- Product of two basis blades: output mask and coefficient. -/
def bladeProduct (g : Fin n → R) (a b : BitVec n) : BitVec n × R :=
  (a ^^^ b, coeff g a b)

/-- The mask of generator `i`. -/
def gen (i : Fin n) : BitVec n := BitVec.twoPow n i

@[simp] theorem getLsbD_gen (i j : Fin n) : (gen i).getLsbD j = decide (i = j) := by
  simp [gen, BitVec.getLsbD_twoPow, Fin.ext_iff]

/-- The permutation sign as a product over pairs of axes. -/
theorem sign_eq_prod (a b : BitVec n) :
    ((-1) ^ swaps a b : R) =
      ∏ i : Fin n, ∏ j : Fin n, if j < i ∧ a.getLsbD i ∧ b.getLsbD j then -1 else 1 := by
  unfold swaps
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sign_xor_left (a b c : BitVec n) :
    ((-1) ^ swaps (a ^^^ b) c : R) = (-1) ^ swaps a c * (-1) ^ swaps b c := by
  simp only [sign_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  by_cases h : j < i <;> cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;>
    cases hc : c.getLsbD j <;> simp [h, ha, hb]

theorem sign_xor_right (a b c : BitVec n) :
    ((-1) ^ swaps a (b ^^^ c) : R) = (-1) ^ swaps a b * (-1) ^ swaps a c := by
  simp only [sign_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  by_cases h : j < i <;> cases ha : a.getLsbD i <;> cases hb : b.getLsbD j <;>
    cases hc : c.getLsbD j <;> simp [h, hb, hc]

theorem metricFactor_assoc (g : Fin n → R) (a b c : BitVec n) :
    metricFactor g (a &&& b) * metricFactor g ((a ^^^ b) &&& c) =
      metricFactor g (b &&& c) * metricFactor g (a &&& (b ^^^ c)) := by
  simp only [metricFactor, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hc : c.getLsbD i <;>
    simp [ha, hb, hc]

/-- Associativity of the blade product, on coefficients. -/
theorem coeff_assoc (g : Fin n → R) (a b c : BitVec n) :
    coeff g a b * coeff g (a ^^^ b) c = coeff g b c * coeff g a (b ^^^ c) := by
  have h := metricFactor_assoc g a b c
  simp only [coeff, sign_xor_left, sign_xor_right]
  linear_combination ((-1) ^ swaps a b * (-1) ^ swaps a c * (-1) ^ swaps b c : R) * h

/-- The scalar blade is a left identity. -/
theorem bladeProduct_zero_left (g : Fin n → R) (a : BitVec n) :
    bladeProduct g 0 a = (a, 1) := by
  simp [bladeProduct, coeff, swaps, metricFactor]

/-- The scalar blade is a right identity. -/
theorem bladeProduct_zero_right (g : Fin n → R) (a : BitVec n) :
    bladeProduct g a 0 = (a, 1) := by
  simp [bladeProduct, coeff, swaps, metricFactor]

theorem swaps_gen_gen (i j : Fin n) : swaps (gen i) (gen j) = if j < i then 1 else 0 := by
  simp only [swaps, getLsbD_gen, decide_eq_true_eq]
  rw [sum_eq_single i, sum_eq_single j] <;> simp +contextual [eq_comm]

/-- A generator squares to its metric entry. -/
theorem bladeProduct_gen_self (g : Fin n → R) (i : Fin n) :
    bladeProduct g (gen i) (gen i) = (0, g i) := by
  simp [bladeProduct, coeff, swaps_gen_gen, metricFactor]

/-- Distinct generators anticommute. -/
theorem bladeProduct_gen_anticomm (g : Fin n → R) {i j : Fin n} (h : i ≠ j) :
    (bladeProduct g (gen i) (gen j)).1 = (bladeProduct g (gen j) (gen i)).1 ∧
      (bladeProduct g (gen i) (gen j)).2 = -(bladeProduct g (gen j) (gen i)).2 := by
  have hm : ∀ k l : Fin n, k ≠ l → metricFactor g (gen k &&& gen l) = 1 := by
    intro k l hkl
    refine prod_eq_one fun m _ => ?_
    have : ¬(k = m ∧ l = m) := fun hh => hkl (hh.1.trans hh.2.symm)
    simp [this]
  refine ⟨BitVec.xor_comm _ _, ?_⟩
  simp only [bladeProduct, coeff, swaps_gen_gen, hm _ _ h, hm _ _ h.symm]
  rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', not_lt_of_gt h']

/-- Product of scaled blades `x • a` and `y • b`. -/
def scaledMul (g : Fin n → R) (p q : BitVec n × R) : BitVec n × R :=
  (p.1 ^^^ q.1, p.2 * q.2 * coeff g p.1 q.1)

/-- Associativity of the blade product for every dimension and diagonal metric. -/
theorem scaledMul_assoc (g : Fin n → R) (p q r : BitVec n × R) :
    scaledMul g (scaledMul g p q) r = scaledMul g p (scaledMul g q r) := by
  refine Prod.ext (BitVec.xor_assoc _ _ _) ?_
  simp only [scaledMul]
  linear_combination (p.2 * q.2 * r.2) * coeff_assoc g p.1 q.1 r.1

end Cowboy
