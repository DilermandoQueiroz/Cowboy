module

public import Cowboy.Reversion

/-!
# Grades and the products defined by mask tests

The outer product, the two contractions and the scalar product keep the terms of the dense product
whose masks pass a test. Each one equals its definition by grades: split both factors into grades
`r` and `s`, multiply, and keep the part of one grade.
-/

@[expose] public section

namespace Cowboy

open Finset

variable {n : ℕ} {R : Type*} [CommRing R]

attribute [-simp] BitVec.getLsbD_eq_getElem

theorem grade_xor (a b : BitVec n) :
    grade (a ^^^ b) + 2 * grade (a &&& b) = grade a + grade b := by
  simp only [grade, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb]

theorem grade_eq_zero_iff (a : BitVec n) : grade a = 0 ↔ a = 0 := by
  refine ⟨fun h => BitVec.eq_of_getLsbD_eq fun i hi => ?_, fun h => h ▸ grade_zero⟩
  simpa using (sum_eq_zero_iff.mp h) ⟨i, hi⟩ (mem_univ _)

/-- A mask test on the left factor is a comparison of grades. -/
theorem and_eq_left_iff (a b : BitVec n) : a &&& b = a ↔ grade (a &&& b) = grade a := by
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have hx := grade_xor a (a &&& b)
  rw [← BitVec.and_assoc, BitVec.and_self] at hx
  have h0 := (grade_eq_zero_iff (a ^^^ (a &&& b))).mp (by omega)
  exact (BitVec.xor_eq_zero_iff.mp h0).symm

theorem grade_le (a : BitVec n) : grade a ≤ n := by
  refine (sum_le_sum fun i _ => ?_ : _ ≤ ∑ _i : Fin n, 1).trans (by simp)
  split_ifs <;> simp

namespace Multivector

variable {g : Fin n → R}

/-- The part of grade `k`. -/
def gradePart (k : ℕ) (x : Multivector g) : Multivector g := fun a => if grade a = k then x a else 0

/-- The terms of `x * y` whose pair of masks passes the test `p`. -/
def maskProduct (p : BitVec n → BitVec n → Prop) [∀ a b, Decidable (p a b)] (x y : Multivector g) :
    Multivector g :=
  fun m => ∑ a, if p a (a ^^^ m) then x a * y (a ^^^ m) * coeff g a (a ^^^ m) else 0

/-- The outer product. -/
def outer (x y : Multivector g) : Multivector g := maskProduct (fun a b => a &&& b = 0) x y

/-- The left contraction. -/
def leftContraction (x y : Multivector g) : Multivector g := maskProduct (fun a b => a &&& b = a) x y

/-- The right contraction. -/
def rightContraction (x y : Multivector g) : Multivector g := maskProduct (fun a b => a &&& b = b) x y

/-- The scalar product, as a multivector that is zero outside mask 0. -/
def scalarProduct (x y : Multivector g) : Multivector g := maskProduct (fun a b => a = b) x y

section MaskProduct

variable (p : BitVec n → BitVec n → Prop) [∀ a b, Decidable (p a b)]

theorem maskProduct_eq_sum (x y : Multivector g) :
    maskProduct p x y = ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
      maskProduct p (gradePart r x) (gradePart s y) := by
  ext m
  simp only [Multivector.sum_apply, maskProduct]
  rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have ha : grade a < n + 1 := Nat.lt_succ_of_le (grade_le a)
  have hb : grade (a ^^^ m) < n + 1 := Nat.lt_succ_of_le (grade_le _)
  rw [sum_eq_single (grade a), sum_eq_single (grade (a ^^^ m))]
  · simp [gradePart]
  · intro s _ hs; simp [gradePart, hs.symm]
  · intro h; exact absurd (mem_range.mpr hb) h
  · intro r _ hr; simp [gradePart, hr.symm]
  · intro h; exact absurd (mem_range.mpr ha) h

variable {p}

/-- If the test keeps exactly the output grade `k`, the product is the part of grade `k`. -/
theorem maskProduct_gradePart {r s k : ℕ}
    (h : ∀ a b : BitVec n, grade a = r → grade b = s → (p a b ↔ grade (a ^^^ b) = k))
    (x y : Multivector g) :
    maskProduct p (gradePart r x) (gradePart s y) =
      gradePart k (gradePart r x * gradePart s y) := by
  ext m
  have h' (a : BitVec n) := h a (a ^^^ m)
  simp only [xor_cancel] at h'
  simp only [maskProduct, gradePart, mul_apply]
  split_ifs with hm
  · refine sum_congr rfl fun a _ => ?_
    by_cases ha : grade a = r <;> by_cases hb : grade (a ^^^ m) = s <;> simp [ha, hb, h', hm]
  · refine sum_eq_zero fun a _ => ?_
    by_cases ha : grade a = r <;> by_cases hb : grade (a ^^^ m) = s <;> simp [ha, hb, h', hm]

theorem maskProduct_gradePart_eq_zero {r s : ℕ}
    (h : ∀ a b : BitVec n, grade a = r → grade b = s → ¬p a b) (x y : Multivector g) :
    maskProduct p (gradePart r x) (gradePart s y) = 0 := by
  ext m
  refine sum_eq_zero fun a _ => ?_
  by_cases ha : grade a = r <;> by_cases hb : grade (a ^^^ m) = s <;> simp [gradePart, ha, hb, h]

end MaskProduct

theorem outer_gradePart (r s : ℕ) (x y : Multivector g) :
    outer (gradePart r x) (gradePart s y) = gradePart (r + s) (gradePart r x * gradePart s y) :=
  maskProduct_gradePart (fun a b ha hb => by
    have := grade_xor a b
    rw [← grade_eq_zero_iff]
    omega) x y

/-- The left contraction keeps grade `s - r`, and is zero when `r > s`. -/
theorem leftContraction_gradePart (r s : ℕ) (x y : Multivector g) :
    leftContraction (gradePart r x) (gradePart s y) =
      if r ≤ s then gradePart (s - r) (gradePart r x * gradePart s y) else 0 := by
  have hx := grade_xor (n := n)
  split_ifs with hrs
  · refine maskProduct_gradePart (fun a b ha hb => ?_) x y
    have := hx a b
    rw [and_eq_left_iff]
    omega
  · refine maskProduct_gradePart_eq_zero (fun a b ha hb => ?_) x y
    have := hx a b
    rw [and_eq_left_iff]
    omega

/-- The right contraction keeps grade `r - s`, and is zero when `s > r`. -/
theorem rightContraction_gradePart (r s : ℕ) (x y : Multivector g) :
    rightContraction (gradePart r x) (gradePart s y) =
      if s ≤ r then gradePart (r - s) (gradePart r x * gradePart s y) else 0 := by
  have hx := grade_xor (n := n)
  split_ifs with hrs
  · refine maskProduct_gradePart (fun a b ha hb => ?_) x y
    have := hx a b
    rw [BitVec.and_comm, and_eq_left_iff, BitVec.and_comm]
    omega
  · refine maskProduct_gradePart_eq_zero (fun a b ha hb => ?_) x y
    have := hx a b
    rw [BitVec.and_comm, and_eq_left_iff, BitVec.and_comm]
    omega

/-- The outer product is the part of grade `r + s`, over all grades `r` of `x` and `s` of `y`. -/
theorem outer_eq_sum (x y : Multivector g) :
    outer x y = ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
      gradePart (r + s) (gradePart r x * gradePart s y) := by
  simp only [← outer_gradePart]
  exact maskProduct_eq_sum _ x y

theorem leftContraction_eq_sum (x y : Multivector g) :
    leftContraction x y = ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
      if r ≤ s then gradePart (s - r) (gradePart r x * gradePart s y) else 0 := by
  simp only [← leftContraction_gradePart]
  exact maskProduct_eq_sum _ x y

theorem rightContraction_eq_sum (x y : Multivector g) :
    rightContraction x y = ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
      if s ≤ r then gradePart (r - s) (gradePart r x * gradePart s y) else 0 := by
  simp only [← rightContraction_gradePart]
  exact maskProduct_eq_sum _ x y

/-- The scalar product is the part of grade 0 of the product. -/
theorem scalarProduct_eq (x y : Multivector g) : scalarProduct x y = gradePart 0 (x * y) := by
  ext m
  simp only [scalarProduct, maskProduct, gradePart, mul_apply, grade_eq_zero_iff]
  by_cases h : m = 0
  · subst h; simp
  · have hne (a : BitVec n) : a ≠ a ^^^ m := fun ha => h (by
      have := congrArg (a ^^^ ·) ha
      simpa [xor_cancel] using this.symm)
    simp only [h, hne, ite_false, sum_const_zero]

end Multivector

end Cowboy
