module

public import Cowboy.Blade
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.FinEnum
public import Mathlib.Tactic.Ring

/-!
# Dense multivectors

A multivector stores one coefficient per mask. The product is the dense formula
`(x * y) m = ∑ a, x a * y (a ^^^ m) * coeff g a (a ^^^ m)`, and it makes multivectors an
associative unital `R`-algebra for every dimension and every diagonal metric.
-/

@[expose] public section

namespace Cowboy

open Finset

variable {n : ℕ} {R : Type*} [CommRing R]

attribute [-simp] BitVec.getLsbD_eq_getElem

/-- Dense multivectors of the algebra with diagonal metric `g`. -/
def Multivector (_g : Fin n → R) : Type _ := BitVec n → R

namespace Multivector

variable {g : Fin n → R}

omit [CommRing R] in
@[ext] theorem ext {x y : Multivector g} (h : ∀ m, x m = y m) : x = y := funext h

/-- The multivector with coefficient 1 on mask `a`. -/
def blade (g : Fin n → R) (a : BitVec n) : Multivector g := fun m => if m = a then 1 else 0

theorem blade_apply (a m : BitVec n) : blade g a m = if m = a then 1 else 0 := rfl

instance : Mul (Multivector g) :=
  ⟨fun x y m => ∑ a, x a * y (a ^^^ m) * coeff g a (a ^^^ m)⟩

instance : One (Multivector g) := ⟨blade g 0⟩

theorem mul_apply (x y : Multivector g) (m : BitVec n) :
    (x * y) m = ∑ a, x a * y (a ^^^ m) * coeff g a (a ^^^ m) := rfl

theorem one_def : (1 : Multivector g) = blade g 0 := rfl

theorem xor_cancel (a b : BitVec n) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- XOR with a fixed mask, as a permutation of the masks. -/
def xorEquiv (a : BitVec n) : BitVec n ≃ BitVec n where
  toFun b := a ^^^ b
  invFun b := a ^^^ b
  left_inv := xor_cancel a
  right_inv := xor_cancel a

protected theorem mul_assoc (x y z : Multivector g) : x * y * z = x * (y * z) := by
  ext m
  simp only [mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (xorEquiv a)]
  refine sum_congr rfl fun b _ => ?_
  simp only [xorEquiv, Equiv.coe_fn_mk, xor_cancel]
  have hc : a ^^^ b ^^^ m = b ^^^ (a ^^^ m) := by
    rw [BitVec.xor_comm a b, BitVec.xor_assoc]
  have h := coeff_assoc g a b (b ^^^ (a ^^^ m))
  rw [xor_cancel] at h
  rw [hc]
  linear_combination (x a * y b * z (b ^^^ (a ^^^ m))) * h

@[simp] theorem coeff_zero_left (a : BitVec n) : coeff g 0#n a = 1 :=
  congrArg Prod.snd (bladeProduct_zero_left g a)

@[simp] theorem coeff_zero_right (a : BitVec n) : coeff g a 0#n = 1 :=
  congrArg Prod.snd (bladeProduct_zero_right g a)

protected theorem one_mul (x : Multivector g) : 1 * x = x := by
  ext m
  rw [mul_apply, sum_eq_single 0#n] <;> simp +contextual [one_def, blade_apply]

protected theorem mul_one (x : Multivector g) : x * 1 = x := by
  ext m
  rw [mul_apply, sum_eq_single m]
  · simp [one_def, blade_apply]
  · intro b _ hb
    simp [one_def, blade_apply, hb]
  · simp

instance : AddCommGroup (Multivector g) := inferInstanceAs (AddCommGroup (BitVec n → R))

instance : Ring (Multivector g) where
  __ := (inferInstance : AddCommGroup (Multivector g))
  mul_assoc := Multivector.mul_assoc
  one_mul := Multivector.one_mul
  mul_one := Multivector.mul_one
  left_distrib x y z := by
    ext m
    change ∑ a, x a * (y (a ^^^ m) + z (a ^^^ m)) * coeff g a (a ^^^ m) =
      (∑ a, x a * y (a ^^^ m) * coeff g a (a ^^^ m)) + ∑ a, x a * z (a ^^^ m) * coeff g a (a ^^^ m)
    simp only [mul_add, add_mul, sum_add_distrib]
  right_distrib x y z := by
    ext m
    change ∑ a, (x a + y a) * z (a ^^^ m) * coeff g a (a ^^^ m) =
      (∑ a, x a * z (a ^^^ m) * coeff g a (a ^^^ m)) + ∑ a, y a * z (a ^^^ m) * coeff g a (a ^^^ m)
    simp only [add_mul, sum_add_distrib]
  zero_mul x := by
    ext m
    change ∑ a, (0 : R) * x (a ^^^ m) * coeff g a (a ^^^ m) = 0
    simp
  mul_zero x := by
    ext m
    change ∑ a, x a * (0 : R) * coeff g a (a ^^^ m) = 0
    simp

@[simp] theorem add_apply (x y : Multivector g) (m : BitVec n) : (x + y) m = x m + y m := rfl
@[simp] theorem zero_apply (m : BitVec n) : (0 : Multivector g) m = 0 := rfl

instance : Algebra R (Multivector g) :=
  letI : Module R (Multivector g) :=
    { smul := fun r x m => r * x m
      one_smul := fun x => funext fun m => _root_.one_mul (x m)
      mul_smul := fun r s x => funext fun m => _root_.mul_assoc r s (x m)
      smul_zero := fun r => funext fun _ => mul_zero r
      smul_add := fun r x y => funext fun m => mul_add r (x m) (y m)
      add_smul := fun r s x => funext fun m => add_mul r s (x m)
      zero_smul := fun x => funext fun m => zero_mul (x m) }
  Algebra.ofModule
    (fun r x y => by
      ext m
      change ∑ a, r * x a * y (a ^^^ m) * coeff g a (a ^^^ m) =
        r * ∑ a, x a * y (a ^^^ m) * coeff g a (a ^^^ m)
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring)
    (fun r x y => by
      ext m
      change ∑ a, x a * (r * y (a ^^^ m)) * coeff g a (a ^^^ m) =
        r * ∑ a, x a * y (a ^^^ m) * coeff g a (a ^^^ m)
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring)

@[simp] theorem smul_apply (r : R) (x : Multivector g) (m : BitVec n) : (r • x) m = r * x m := rfl

/-- The dense product restricted to basis blades is the bitmask blade product. -/
theorem blade_mul_blade (a b : BitVec n) :
    blade g a * blade g b = coeff g a b • blade g (a ^^^ b) := by
  ext m
  rw [mul_apply, sum_eq_single a]
  · by_cases h : m = a ^^^ b
    · subst h; simp [blade_apply, xor_cancel]
    · have : a ^^^ m ≠ b := fun hh => h (by rw [← hh, xor_cancel])
      simp [blade_apply, h, this]
  · intro c _ hc; simp [blade_apply, hc]
  · simp

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Multivector g) (m : BitVec n) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [sum_insert hi, ih]

theorem sum_smul_blade (x : Multivector g) : ∑ a, x a • blade g a = x := by
  ext m
  rw [sum_apply, sum_eq_single m] <;> simp +contextual [blade_apply, eq_comm]

end Multivector

end Cowboy
