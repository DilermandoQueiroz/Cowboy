import Cowboy
import CowboyRust

/-!
# Audit of the main results

Each main theorem is restated here and its axioms are pinned, so that `lake build --wfail`
fails when a proof uses `sorry` or a new axiom, or when a statement changes. The definitions
that the statements depend on are pinned too, because a changed definition changes the meaning
of a theorem without changing its text.
-/

namespace Audit

open Cowboy Finset

variable {n : ℕ} {R : Type*} [CommRing R] (g : Fin n → R)

/-! ## Definitions -/

example (a b : BitVec n) : swaps a b =
    ∑ i : Fin n, ∑ j : Fin n, if j < i ∧ a.getLsbD i ∧ b.getLsbD j then 1 else 0 := rfl
example (m : BitVec n) : metricFactor g m = ∏ i : Fin n, if m.getLsbD i then g i else 1 := rfl
example (a b : BitVec n) : coeff g a b = (-1) ^ swaps a b * metricFactor g (a &&& b) := rfl
example (a b : BitVec n) : bladeProduct g a b = (a ^^^ b, coeff g a b) := rfl
example (i : Fin n) : (gen i : BitVec n) = BitVec.twoPow n i := rfl
example (p q : BitVec n × R) :
    scaledMul g p q = (p.1 ^^^ q.1, p.2 * q.2 * coeff g p.1 q.1) := rfl
example : Multivector g = (BitVec n → R) := rfl
example (a : BitVec n) : Multivector.blade g a = fun m => if m = a then 1 else 0 := rfl
example (x y : Multivector g) (m : BitVec n) :
    (x * y) m = ∑ a, x a * y (a ^^^ m) * coeff g a (a ^^^ m) := rfl
example : (1 : Multivector g) = Multivector.blade g 0 := rfl
example (x y : Multivector g) (m : BitVec n) : (x + y) m = x m + y m := rfl
example (r : R) (x : Multivector g) (m : BitVec n) : (r • x) m = r * x m := rfl
example (v : Fin n → R) : diagForm g v = ∑ i, g i * (v i * v i) := diagForm_apply g v
example (a : BitVec n) : cliffordBlade g a =
    orderedProd (fun i => CliffordAlgebra.ι (diagForm g) (Pi.single i 1)) a n := rfl
example {A : Type*} [Monoid A] (f : Fin n → A) (a : BitVec n) : orderedProd f a 0 = 1 := rfl
example {A : Type*} [Monoid A] (f : Fin n → A) (a : BitVec n) (k : ℕ) (h : k < n) :
    orderedProd f a (k + 1) = orderedProd f a k * if a.getLsbD k then f ⟨k, h⟩ else 1 := by
  simp [orderedProd, h]

open Aeneas.Std in
example (metric : Slice I8) (i : ℕ) : CowboyRust.metricFn metric i = (metric.val[i]!).val := rfl

/-! ## Statements -/

example (a : BitVec n) : bladeProduct g 0 a = (a, 1) := bladeProduct_zero_left g a
example (a : BitVec n) : bladeProduct g a 0 = (a, 1) := bladeProduct_zero_right g a
example (i : Fin n) : bladeProduct g (gen i) (gen i) = (0, g i) := bladeProduct_gen_self g i
example {i j : Fin n} (h : i ≠ j) :
    (bladeProduct g (gen i) (gen j)).1 = (bladeProduct g (gen j) (gen i)).1 ∧
      (bladeProduct g (gen i) (gen j)).2 = -(bladeProduct g (gen j) (gen i)).2 :=
  bladeProduct_gen_anticomm g h
example (p q r : BitVec n × R) :
    scaledMul g (scaledMul g p q) r = scaledMul g p (scaledMul g q r) := scaledMul_assoc g p q r
example (x y z : Multivector g) : x * y * z = x * (y * z) := Multivector.mul_assoc x y z
example (x : Multivector g) : 1 * x = x := Multivector.one_mul x
example (x : Multivector g) : x * 1 = x := Multivector.mul_one x
example (a b : BitVec n) : Multivector.blade g a * Multivector.blade g b =
    coeff g a b • Multivector.blade g (a ^^^ b) := Multivector.blade_mul_blade a b
example : Algebra R (Multivector g) := inferInstance
noncomputable example : CliffordAlgebra (diagForm g) ≃ₐ[R] Multivector g := cliffordEquiv g
example (v : Fin n → R) : cliffordEquiv g (CliffordAlgebra.ι (diagForm g) v) =
    ∑ i, v i • Multivector.blade g (gen i) := cliffordEquiv_ι g v
example (a : BitVec n) : cliffordEquiv g (cliffordBlade g a) = Multivector.blade g a :=
  cliffordEquiv_cliffordBlade g a
example (a b : BitVec n) :
    cliffordBlade g a * cliffordBlade g b = coeff g a b • cliffordBlade g (a ^^^ b) :=
  cliffordBlade_mul g a b

/-! ## Statement proved through translation

`cowboy_core.blade_sign.blade_sign` is generated from the Rust core. `ok` means that it ends without a
panic, and `setWidth` drops the mask bits at or above the number of axes. -/

open Aeneas.Std in
example (metric : Slice I8) (a b : U32) (hlen : metric.length ≤ 32)
    (hm : ∀ i < metric.length, CowboyRust.metricFn metric i = -1 ∨
      CowboyRust.metricFn metric i = 0 ∨ CowboyRust.metricFn metric i = 1) :
    ∃ c, cowboy_core.blade_sign.blade_sign metric a b = Result.ok c ∧
      c.val = coeff (fun i : Fin metric.length => CowboyRust.metricFn metric i)
        (a.bv.setWidth metric.length) (b.bv.setWidth metric.length) :=
  CowboyRust.blade_sign_spec metric a b hlen hm

/-! ## Conventions on examples: axis order e0 e1 e2 e3, squares 0 1 1 1 -/

def pga : Fin 4 → ℤ := ![0, 1, 1, 1]

example : bladeProduct pga 0b0010#4 0b0100#4 = (0b0110#4, 1) := by decide
example : bladeProduct pga 0b0100#4 0b0010#4 = (0b0110#4, -1) := by decide
example : bladeProduct pga 0b0110#4 0b0110#4 = (0#4, -1) := by decide
example : bladeProduct pga 0b0011#4 0b0101#4 = (0b0110#4, 0) := by decide

/-! ## Axioms -/

/-- info: 'Cowboy.bladeProduct_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.bladeProduct_zero_left

/-- info: 'Cowboy.bladeProduct_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.bladeProduct_zero_right

/-- info: 'Cowboy.bladeProduct_gen_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.bladeProduct_gen_self

/-- info: 'Cowboy.bladeProduct_gen_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.bladeProduct_gen_anticomm

/-- info: 'Cowboy.scaledMul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.scaledMul_assoc

/-- info: 'Cowboy.Multivector.mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.mul_assoc

/-- info: 'Cowboy.Multivector.one_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.one_mul

/-- info: 'Cowboy.Multivector.mul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.mul_one

/-- info: 'Cowboy.Multivector.blade_mul_blade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.blade_mul_blade

/-- info: 'Cowboy.Multivector.instAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.instAlgebra

/-- info: 'Cowboy.cliffordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.cliffordEquiv

/-- info: 'Cowboy.cliffordEquiv_ι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.cliffordEquiv_ι

/-- info: 'Cowboy.cliffordEquiv_cliffordBlade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.cliffordEquiv_cliffordBlade

/-- info: 'Cowboy.cliffordBlade_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.cliffordBlade_mul

/-- info: 'CowboyRust.blade_sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CowboyRust.blade_sign_spec

end Audit
