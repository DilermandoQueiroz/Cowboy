import Cowboy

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

end Audit
