module

public import Cowboy.Grades

/-!
# Complements and the regressive product

The right complement `J` and the left complement `J'` send a basis blade to the blade of the
remaining axes, with the sign for which `a ^ J a = I` and `J' a ^ a = I`. They use no metric. The
regressive product is `J' (J x ^ J y)`.
-/

@[expose] public section

namespace Cowboy

open Finset

variable {n : ℕ} {R : Type*} [CommRing R]

attribute [-simp] BitVec.getLsbD_eq_getElem

/-- The mask of the axes that are not in `a`. -/
def rest (a : BitVec n) : BitVec n := BitVec.allOnes n ^^^ a

@[simp] theorem rest_rest (a : BitVec n) : rest (rest a) = a := Multivector.xor_cancel _ _

theorem getLsbD_rest (a : BitVec n) (i : Fin n) : (rest a).getLsbD i = !a.getLsbD i := by
  simp [rest]

theorem and_rest (a : BitVec n) : a &&& rest a = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [getLsbD_rest a ⟨i, hi⟩]

theorem grade_rest (a : BitVec n) : grade (rest a) = n - grade a := by
  have h : grade a + grade (rest a) = n := by
    rw [grade, grade, ← sum_add_distrib]
    refine (sum_congr rfl fun i _ => ?_).trans (by simp : ∑ _i : Fin n, 1 = n)
    cases h : a.getLsbD i <;> simp [getLsbD_rest, h]
  omega

/-- Moving blade `a` past blade `b` exchanges every pair of generators, except the shared ones. -/
theorem swaps_add_swaps (a b : BitVec n) :
    swaps a b + swaps b a + grade (a &&& b) = grade a * grade b := by
  have hs : swaps b a =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ a.getLsbD i ∧ b.getLsbD j then 1 else 0 := by
    rw [swaps, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [and_comm]
  have hd : grade (a &&& b) =
      ∑ i : Fin n, ∑ j : Fin n, if i = j ∧ a.getLsbD i ∧ b.getLsbD j then 1 else 0 :=
    sum_congr rfl fun i _ => by simp [ite_and]
  rw [hs, hd, swaps, grade, grade, sum_mul_sum]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · cases a.getLsbD i <;> cases b.getLsbD j <;> simp [h, h.ne, h.not_gt]
  · subst h; cases a.getLsbD i <;> cases b.getLsbD i <;> simp
  · cases a.getLsbD i <;> cases b.getLsbD j <;> simp [h, h.ne', h.not_gt]

theorem metricFactor_null (m : BitVec n) :
    metricFactor (0 : Fin n → R) m = if m = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, metricFactor]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, m.getLsbD i = true := by
      by_contra hc
      exact h (BitVec.eq_of_getLsbD_eq fun i hi => by simpa using fun e => hc ⟨⟨i, hi⟩, e⟩)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

namespace Multivector

variable {g : Fin n → R}

/-- The right complement `J`. -/
def rightComplement (x : Multivector g) : Multivector g :=
  fun m => (-1) ^ swaps (rest m) m * x (rest m)

/-- The left complement `J'`. -/
def leftComplement (x : Multivector g) : Multivector g :=
  fun m => (-1) ^ swaps m (rest m) * x (rest m)

/-- The regressive product. -/
def regressive (x y : Multivector g) : Multivector g :=
  leftComplement (outer (rightComplement x) (rightComplement y))

/-- The blade `I` of all the axes. -/
def pseudoscalar (g : Fin n → R) : Multivector g := blade g (BitVec.allOnes n)

theorem leftComplement_rightComplement (x : Multivector g) :
    leftComplement (rightComplement x) = x := by
  ext m
  simp only [leftComplement, rightComplement, rest_rest]
  rw [← _root_.mul_assoc, neg_one_pow_mul_self, _root_.one_mul]

theorem rightComplement_leftComplement (x : Multivector g) :
    rightComplement (leftComplement x) = x := by
  ext m
  simp only [leftComplement, rightComplement, rest_rest]
  rw [← _root_.mul_assoc, neg_one_pow_mul_self, _root_.one_mul]

/-- On grade `k` the two complements differ by the sign `(-1) ^ (k * (n - k))`. -/
theorem rightComplement_gradePart (k : ℕ) (x : Multivector g) :
    rightComplement (gradePart k x) =
      (-1 : R) ^ (k * (n - k)) • leftComplement (gradePart k x) := by
  ext m
  rw [smul_apply]
  simp only [leftComplement, rightComplement, gradePart]
  split_ifs with h
  · have hs := swaps_add_swaps (rest m) m
    have hg : grade m = n - k := by rw [← h, ← grade_rest, rest_rest]
    rw [BitVec.and_comm, and_rest, (grade_eq_zero_iff _).mpr rfl, add_zero, h, hg] at hs
    rw [← hs, pow_add]
    linear_combination (-(-1) ^ swaps (rest m) m * x (rest m)) *
      neg_one_pow_mul_self (R := R) (swaps m (rest m))
  · simp

/-- The same coefficients in the algebra whose axes all square to 0. -/
def toNull (x : Multivector g) : Multivector (0 : Fin n → R) := x

/-- The outer product is the geometric product of the algebra whose axes all square to 0. -/
theorem toNull_outer (x y : Multivector g) : toNull (outer x y) = toNull x * toNull y := by
  ext m
  change ∑ a, (if a &&& (a ^^^ m) = 0 then x a * y (a ^^^ m) * coeff g a (a ^^^ m) else 0) =
    ∑ a, x a * y (a ^^^ m) * coeff 0 a (a ^^^ m)
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a &&& (a ^^^ m) = 0
  · simp [coeff, h, metricFactor]
  · rw [ite_eq_right h, coeff, metricFactor_null, ite_eq_right h, mul_zero, mul_zero]

theorem outer_assoc (x y z : Multivector g) : outer (outer x y) z = outer x (outer y z) := by
  change toNull (outer (outer x y) z) = toNull (outer x (outer y z))
  simp only [toNull_outer, _root_.mul_assoc]

theorem one_outer (x : Multivector g) : outer 1 x = x :=
  (toNull_outer 1 x).trans (Multivector.one_mul (toNull x))

theorem outer_one (x : Multivector g) : outer x 1 = x :=
  (toNull_outer x 1).trans (Multivector.mul_one (toNull x))

theorem rightComplement_blade (a : BitVec n) :
    rightComplement (blade g a) = (-1 : R) ^ swaps a (rest a) • blade g (rest a) := by
  ext m
  simp only [rightComplement, smul_apply, blade_apply]
  by_cases h : m = rest a
  · simp [h]
  · have h' : rest m ≠ a := fun e => h (by rw [← e, rest_rest])
    simp [h, h']

theorem leftComplement_blade (a : BitVec n) :
    leftComplement (blade g a) = (-1 : R) ^ swaps (rest a) a • blade g (rest a) := by
  ext m
  simp only [leftComplement, smul_apply, blade_apply]
  by_cases h : m = rest a
  · simp [h]
  · have h' : rest m ≠ a := fun e => h (by rw [← e, rest_rest])
    simp [h, h']

theorem smul_blade_outer {a b : BitVec n} (h : a &&& b = 0) (r s : R) :
    outer (r • blade g a) (s • blade g b) = (r * s * (-1) ^ swaps a b) • blade g (a ^^^ b) := by
  ext m
  change ∑ c, (if c &&& (c ^^^ m) = 0 then
    r * blade g a c * (s * blade g b (c ^^^ m)) * coeff g c (c ^^^ m) else 0) = _
  rw [sum_eq_single a]
  · by_cases hm : m = a ^^^ b
    · subst hm; simp [blade_apply, xor_cancel, h, coeff, metricFactor]
    · have : a ^^^ m ≠ b := fun e => hm (by rw [← e, xor_cancel])
      simp [blade_apply, hm, this]
  · intro c _ hc; simp [blade_apply, hc]
  · simp

/-- On a basis blade, `a ^ J a = I`. -/
theorem blade_outer_rightComplement (a : BitVec n) :
    outer (blade g a) (rightComplement (blade g a)) = pseudoscalar g := by
  have h := smul_blade_outer (g := g) (and_rest a) 1 ((-1) ^ swaps a (rest a))
  rw [one_smul, _root_.one_mul, neg_one_pow_mul_self, one_smul] at h
  rw [rightComplement_blade, h, rest, BitVec.xor_comm _ a, xor_cancel, pseudoscalar]

/-- On a basis blade, `J' a ^ a = I`. -/
theorem leftComplement_outer_blade (a : BitVec n) :
    outer (leftComplement (blade g a)) (blade g a) = pseudoscalar g := by
  have h := smul_blade_outer (g := g) ((BitVec.and_comm _ _).trans (and_rest a))
    ((-1) ^ swaps (rest a) a) 1
  rw [one_smul, _root_.mul_one, neg_one_pow_mul_self, one_smul] at h
  rw [leftComplement_blade, h, rest, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
    pseudoscalar]

theorem rightComplement_pseudoscalar : rightComplement (pseudoscalar g) = 1 := by
  have h : rest (BitVec.allOnes n) = 0 := BitVec.xor_self
  rw [pseudoscalar, rightComplement_blade, h, one_def]
  simp [swaps]

theorem regressive_assoc (x y z : Multivector g) :
    regressive (regressive x y) z = regressive x (regressive y z) := by
  simp only [regressive, rightComplement_leftComplement, outer_assoc]

theorem pseudoscalar_regressive (x : Multivector g) : regressive (pseudoscalar g) x = x := by
  rw [regressive, rightComplement_pseudoscalar, one_outer, leftComplement_rightComplement]

theorem regressive_pseudoscalar (x : Multivector g) : regressive x (pseudoscalar g) = x := by
  rw [regressive, rightComplement_pseudoscalar, outer_one, leftComplement_rightComplement]

end Multivector

end Cowboy
