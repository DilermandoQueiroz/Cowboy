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

/-! ## Gradient of the geometric product -/

section Gradient

open Multivector

example (u v : Multivector g) : pair u v = ∑ m, u m * v m := rfl
example (x y w : Multivector g) : trilinear x y w =
    ∑ a, ∑ b, coeff g a b * x a * y b * w (a ^^^ b) := rfl
example (y w : Multivector g) (a : BitVec n) :
    gradLeft y w a = ∑ b, coeff g a b * y b * w (a ^^^ b) := rfl
example (x w : Multivector g) (b : BitVec n) :
    gradRight x w b = ∑ a, coeff g a b * x a * w (a ^^^ b) := rfl
example (g : Fin n → ℝ) (L : Multivector g → ℝ) (w x : Multivector g) :
    HasCoeffGradientAt L w x ↔
      HasGradientAt (fun u : EuclideanSpace ℝ (BitVec n) => L (WithLp.ofLp u))
        (WithLp.toLp 2 w) (WithLp.toLp 2 x) := Iff.rfl

example (x y w : Multivector g) : pair w (x * y) = trilinear x y w := pair_mul x y w
example (w h y : Multivector g) : pair w (h * y) = pair h (gradLeft y w) := pair_mul_left w h y
example (w x h : Multivector g) : pair w (x * h) = pair h (gradRight x w) := pair_mul_right w x h
example (y w z : Multivector g) : z = gradLeft y w ↔ ∀ h, pair w (h * y) = pair h z :=
  eq_gradLeft_iff y w z
example (x w z : Multivector g) : z = gradRight x w ↔ ∀ h, pair w (x * h) = pair h z :=
  eq_gradRight_iff x w z
example (u h w : Multivector g) : pair u (gradLeft h w) = pair h (gradRight u w) :=
  pair_gradLeft_left u h w
example (u y h : Multivector g) : pair u (gradLeft y h) = pair h (u * y) :=
  pair_gradLeft_right u y h
example (u h w : Multivector g) : pair u (gradRight h w) = pair h (gradLeft u w) :=
  pair_gradRight_left u h w
example (u x h : Multivector g) : pair u (gradRight x h) = pair h (x * u) :=
  pair_gradRight_right u x h
example {i : Fin n} (hi : g i ≠ 1) :
    gradLeft (blade g (gen i)) (blade g (gen i)) ≠ blade g (gen i) * blade g (gen i) :=
  gradLeft_ne_short_form g hi

variable {g : Fin n → ℝ} {L : Multivector g → ℝ} {x y w u : Multivector g}

example (hL : HasCoeffGradientAt L w x) (m : BitVec n) :
    HasDerivAt (fun t : ℝ => L (x + t • blade g m)) (w m) 0 := hL.hasDerivAt m
example (hL : HasCoeffGradientAt L w (x * y)) :
    HasCoeffGradientAt (fun z => L (z * y)) (gradLeft y w) x := hasCoeffGradientAt_mul_left hL
example (hL : HasCoeffGradientAt L w (x * y)) :
    HasCoeffGradientAt (fun z => L (x * z)) (gradRight x w) y := hasCoeffGradientAt_mul_right hL
example (hL : HasCoeffGradientAt L u (gradLeft y w)) :
    HasCoeffGradientAt (fun z => L (gradLeft z w)) (gradRight u w) y :=
  hasCoeffGradientAt_gradLeft_left hL
example (hL : HasCoeffGradientAt L u (gradLeft y w)) :
    HasCoeffGradientAt (fun z => L (gradLeft y z)) (u * y) w :=
  hasCoeffGradientAt_gradLeft_right hL
example (hL : HasCoeffGradientAt L u (gradRight x w)) :
    HasCoeffGradientAt (fun z => L (gradRight z w)) (gradLeft u w) x :=
  hasCoeffGradientAt_gradRight_left hL
example (hL : HasCoeffGradientAt L u (gradRight x w)) :
    HasCoeffGradientAt (fun z => L (gradRight x z)) (x * u) w :=
  hasCoeffGradientAt_gradRight_right hL

end Gradient

/-! ## The short form `w * reverse y` fails

With `y = w` equal to one generator, which is its own reverse: `e0` of Cl(3,0,1), a null axis,
and `e2` of Cl(1,3), a negative axis. Each line gives the scalar coefficient. -/

def sta : Fin 4 → ℤ := ![1, -1, -1, -1]

example : Multivector.gradLeft (.blade pga (gen 0)) (.blade pga (gen 0)) 0 = 1 :=
  Multivector.gradLeft_gen_gen pga 0
example : (Multivector.blade pga (gen 0) * .blade pga (gen 0)) 0 = 0 :=
  Multivector.gen_mul_gen pga 0
example : Multivector.gradLeft (.blade sta (gen 1)) (.blade sta (gen 1)) 0 = 1 :=
  Multivector.gradLeft_gen_gen sta 1
example : (Multivector.blade sta (gen 1) * .blade sta (gen 1)) 0 = -1 :=
  Multivector.gen_mul_gen sta 1

/-! ## Reversion, grade involution and norm -/

section Reversion

open Multivector

example (a : BitVec n) : grade a = ∑ i : Fin n, if a.getLsbD i then 1 else 0 := rfl
example (x : Multivector g) (a : BitVec n) :
    reverse x a = (-1) ^ (grade a * (grade a - 1) / 2) * x a := rfl
example (x : Multivector g) (a : BitVec n) : involute x a = (-1) ^ grade a * x a := rfl
example (x : Multivector g) : normSquared x = (reverse x * x) 0 := rfl

example (x y : Multivector g) : reverse (x * y) = reverse y * reverse x := reverse_mul x y
example (x y : Multivector g) : involute (x * y) = involute x * involute y := involute_mul x y
example (u : CliffordAlgebra (diagForm g)) :
    cliffordEquiv g (CliffordAlgebra.reverse u) = reverse (cliffordEquiv g u) :=
  cliffordEquiv_reverse g u
example (u : CliffordAlgebra (diagForm g)) :
    cliffordEquiv g (CliffordAlgebra.involute u) = involute (cliffordEquiv g u) :=
  cliffordEquiv_involute g u
example (x : Multivector g) : normSquared x = ∑ a, metricFactor g a * x a ^ 2 := normSquared_eq x
example : (∀ y w : Multivector g, gradLeft y w = w * reverse y) ↔ ∀ i, g i = 1 :=
  gradLeft_eq_mul_reverse_iff g

/-- The signs on grades 0 to 5 in the table of the conventions. -/
example : (List.range 6).map (fun k => (-1 : ℤ) ^ (k * (k - 1) / 2)) = [1, 1, -1, -1, 1, 1] := by
  decide
example : (List.range 6).map (fun k => (-1 : ℤ) ^ k) = [1, -1, 1, -1, 1, -1] := by decide

end Reversion

/-! ## Grades and the products defined by mask tests

In `maskProduct`, `a` is the mask of the left factor and `a ^^^ m` the mask of the right one. -/

section Grades

open Multivector

example (k : ℕ) (x : Multivector g) (a : BitVec n) :
    gradePart k x a = if grade a = k then x a else 0 := rfl
example (p : BitVec n → BitVec n → Prop) [∀ a b, Decidable (p a b)] (x y : Multivector g)
    (m : BitVec n) : maskProduct p x y m =
      ∑ a, if p a (a ^^^ m) then x a * y (a ^^^ m) * coeff g a (a ^^^ m) else 0 := rfl
example (x y : Multivector g) : outer x y = maskProduct (fun a b => a &&& b = 0) x y := rfl
example (x y : Multivector g) :
    leftContraction x y = maskProduct (fun a b => a &&& b = a) x y := rfl
example (x y : Multivector g) :
    rightContraction x y = maskProduct (fun a b => a &&& b = b) x y := rfl
example (x y : Multivector g) : scalarProduct x y = maskProduct (fun a b => a = b) x y := rfl

example (a : BitVec n) : grade a ≤ n := grade_le a
example (r s : ℕ) (x y : Multivector g) : outer (gradePart r x) (gradePart s y) =
    gradePart (r + s) (gradePart r x * gradePart s y) := outer_gradePart r s x y
example (r s : ℕ) (x y : Multivector g) : leftContraction (gradePart r x) (gradePart s y) =
    if r ≤ s then gradePart (s - r) (gradePart r x * gradePart s y) else 0 :=
  leftContraction_gradePart r s x y
example (r s : ℕ) (x y : Multivector g) : rightContraction (gradePart r x) (gradePart s y) =
    if s ≤ r then gradePart (r - s) (gradePart r x * gradePart s y) else 0 :=
  rightContraction_gradePart r s x y
example (x y : Multivector g) : outer x y = ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
    gradePart (r + s) (gradePart r x * gradePart s y) := outer_eq_sum x y
example (x y : Multivector g) : leftContraction x y = ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
    if r ≤ s then gradePart (s - r) (gradePart r x * gradePart s y) else 0 :=
  leftContraction_eq_sum x y
example (x y : Multivector g) : rightContraction x y = ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
    if s ≤ r then gradePart (r - s) (gradePart r x * gradePart s y) else 0 :=
  rightContraction_eq_sum x y
example (x y : Multivector g) : scalarProduct x y = gradePart 0 (x * y) := scalarProduct_eq x y

end Grades

/-! ## Complements and the regressive product -/

section Complements

open Multivector

example (a : BitVec n) : rest a = BitVec.allOnes n ^^^ a := rfl
example (x : Multivector g) (m : BitVec n) :
    rightComplement x m = (-1) ^ swaps (rest m) m * x (rest m) := rfl
example (x : Multivector g) (m : BitVec n) :
    leftComplement x m = (-1) ^ swaps m (rest m) * x (rest m) := rfl
example (x y : Multivector g) : regressive x y =
    leftComplement (outer (rightComplement x) (rightComplement y)) := rfl
example : pseudoscalar g = blade g (BitVec.allOnes n) := rfl

example (a : BitVec n) : outer (blade g a) (rightComplement (blade g a)) = pseudoscalar g :=
  blade_outer_rightComplement a
example (a : BitVec n) : outer (leftComplement (blade g a)) (blade g a) = pseudoscalar g :=
  leftComplement_outer_blade a
example (x : Multivector g) : leftComplement (rightComplement x) = x :=
  leftComplement_rightComplement x
example (x : Multivector g) : rightComplement (leftComplement x) = x :=
  rightComplement_leftComplement x
example (k : ℕ) (x : Multivector g) : rightComplement (gradePart k x) =
    (-1 : R) ^ (k * (n - k)) • leftComplement (gradePart k x) := rightComplement_gradePart k x
example (x : Multivector g) : regressive (pseudoscalar g) x = x := pseudoscalar_regressive x
example (x : Multivector g) : regressive x (pseudoscalar g) = x := regressive_pseudoscalar x
example (x y z : Multivector g) : outer (outer x y) z = outer x (outer y z) := outer_assoc x y z
example (x y z : Multivector g) :
    regressive (regressive x y) z = regressive x (regressive y z) := regressive_assoc x y z

end Complements

/-! ## Inverse through the reverse, over a field -/

section Inverse

open Multivector

variable {K : Type*} [Field K] {g : Fin n → K}

example (x : Multivector g) :
    inverseViaReverse x = ((x * reverse x) 0)⁻¹ • reverse x := rfl

example {x : Multivector g} {s : K} (hs : s ≠ 0) (h : x * reverse x = s • 1) :
    x * inverseViaReverse x = 1 := mul_inverseViaReverse hs h
example {x : Multivector g} {s : K} (hs : s ≠ 0) (h : x * reverse x = s • 1) :
    inverseViaReverse x * x = 1 := inverseViaReverse_mul hs h
example {x y : Multivector g} (h : x * y = 1) : y * x = 1 := mul_eq_one_symm h
example {x : Multivector g} (h : x * reverse x = 0) (y : Multivector g) :
    x * y ≠ 1 ∧ y * x ≠ 1 := no_inverse_of_mul_reverse_eq_zero h y

end Inverse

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

/-- info: 'Cowboy.Multivector.pair_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.pair_mul

/-- info: 'Cowboy.Multivector.pair_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.pair_mul_left

/-- info: 'Cowboy.Multivector.pair_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.pair_mul_right

/-- info: 'Cowboy.Multivector.eq_gradLeft_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.eq_gradLeft_iff

/-- info: 'Cowboy.Multivector.eq_gradRight_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.eq_gradRight_iff

/-- info: 'Cowboy.Multivector.pair_gradLeft_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.pair_gradLeft_left

/-- info: 'Cowboy.Multivector.pair_gradLeft_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.pair_gradLeft_right

/-- info: 'Cowboy.Multivector.pair_gradRight_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.pair_gradRight_left

/-- info: 'Cowboy.Multivector.pair_gradRight_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.pair_gradRight_right

/-- info: 'Cowboy.Multivector.gradLeft_gen_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.gradLeft_gen_gen

/-- info: 'Cowboy.Multivector.gen_mul_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.gen_mul_gen

/-- info: 'Cowboy.Multivector.gradLeft_ne_short_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.gradLeft_ne_short_form

/-- info: 'Cowboy.Multivector.HasCoeffGradientAt.hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.HasCoeffGradientAt.hasDerivAt

/-- info: 'Cowboy.Multivector.hasCoeffGradientAt_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.hasCoeffGradientAt_mul_left

/-- info: 'Cowboy.Multivector.hasCoeffGradientAt_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.hasCoeffGradientAt_mul_right

/-- info: 'Cowboy.Multivector.hasCoeffGradientAt_gradLeft_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.hasCoeffGradientAt_gradLeft_left

/-- info: 'Cowboy.Multivector.hasCoeffGradientAt_gradLeft_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.hasCoeffGradientAt_gradLeft_right

/-- info: 'Cowboy.Multivector.hasCoeffGradientAt_gradRight_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.hasCoeffGradientAt_gradRight_left

/-- info: 'Cowboy.Multivector.hasCoeffGradientAt_gradRight_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.hasCoeffGradientAt_gradRight_right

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

/-- info: 'Cowboy.Multivector.reverse_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.reverse_mul

/-- info: 'Cowboy.Multivector.involute_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.involute_mul

/-- info: 'Cowboy.Multivector.normSquared_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.normSquared_eq

/-- info: 'Cowboy.Multivector.gradLeft_eq_mul_reverse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.gradLeft_eq_mul_reverse_iff

/-- info: 'Cowboy.cliffordEquiv_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.cliffordEquiv_reverse

/-- info: 'Cowboy.cliffordEquiv_involute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.cliffordEquiv_involute

/-- info: 'Cowboy.grade_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.grade_le

/-- info: 'Cowboy.Multivector.outer_gradePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.outer_gradePart

/-- info: 'Cowboy.Multivector.leftContraction_gradePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.leftContraction_gradePart

/-- info: 'Cowboy.Multivector.rightContraction_gradePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.rightContraction_gradePart

/-- info: 'Cowboy.Multivector.outer_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.outer_eq_sum

/-- info: 'Cowboy.Multivector.leftContraction_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.leftContraction_eq_sum

/-- info: 'Cowboy.Multivector.rightContraction_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.rightContraction_eq_sum

/-- info: 'Cowboy.Multivector.scalarProduct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.scalarProduct_eq

/-- info: 'Cowboy.Multivector.blade_outer_rightComplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.blade_outer_rightComplement

/-- info: 'Cowboy.Multivector.leftComplement_outer_blade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.leftComplement_outer_blade

/-- info: 'Cowboy.Multivector.leftComplement_rightComplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.leftComplement_rightComplement

/-- info: 'Cowboy.Multivector.rightComplement_leftComplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.rightComplement_leftComplement

/-- info: 'Cowboy.Multivector.rightComplement_gradePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.rightComplement_gradePart

/-- info: 'Cowboy.Multivector.pseudoscalar_regressive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.pseudoscalar_regressive

/-- info: 'Cowboy.Multivector.regressive_pseudoscalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.regressive_pseudoscalar

/-- info: 'Cowboy.Multivector.outer_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.outer_assoc

/-- info: 'Cowboy.Multivector.regressive_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.regressive_assoc

/-- info: 'Cowboy.Multivector.mul_inverseViaReverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.mul_inverseViaReverse

/-- info: 'Cowboy.Multivector.inverseViaReverse_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.inverseViaReverse_mul

/-- info: 'Cowboy.Multivector.mul_eq_one_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.mul_eq_one_symm

/-- info: 'Cowboy.Multivector.no_inverse_of_mul_reverse_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cowboy.Multivector.no_inverse_of_mul_reverse_eq_zero

/-- info: 'CowboyRust.blade_sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CowboyRust.blade_sign_spec

end Audit
