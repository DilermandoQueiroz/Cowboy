module

public import Cowboy.Multivector
public import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The bitmask algebra is Mathlib's Clifford algebra

For the quadratic form `Q v = ∑ i, g i * v i ^ 2`, the dense bitmask algebra is isomorphic to
`CliffordAlgebra Q`, and the isomorphism sends the increasing product of the generators of a
mask to the basis blade of that mask.
-/

@[expose] public section

namespace Cowboy

open Finset Multivector

variable {n : ℕ} {R : Type*} [CommRing R]

attribute [-simp] BitVec.getLsbD_eq_getElem

/-- The diagonal quadratic form with entries `g`. -/
def diagForm (g : Fin n → R) : QuadraticForm R (Fin n → R) :=
  QuadraticMap.weightedSumSquares R g

theorem diagForm_apply (g : Fin n → R) (v : Fin n → R) :
    diagForm g v = ∑ i, g i * (v i * v i) := by
  simp [diagForm, QuadraticMap.weightedSumSquares_apply]

/-- Embedding of vectors as combinations of generator blades. -/
def vec (g : Fin n → R) : (Fin n → R) →ₗ[R] Multivector g where
  toFun v := ∑ i, v i • blade g (gen i)
  map_add' u v := by simp [add_smul, sum_add_distrib]
  map_smul' r v := by simp [mul_smul, smul_sum]

theorem vec_apply (g : Fin n → R) (v : Fin n → R) :
    vec g v = ∑ i, v i • blade g (gen i) := rfl

theorem vec_single (g : Fin n → R) (i : Fin n) : vec g (Pi.single i 1) = blade g (gen i) := by
  rw [vec_apply, sum_eq_single i] <;> simp +contextual

theorem blade_gen_sq (g : Fin n → R) (i : Fin n) :
    blade g (gen i) * blade g (gen i) = algebraMap R _ (g i) := by
  have h := congrArg Prod.snd (bladeProduct_gen_self g i)
  simp only [bladeProduct] at h
  rw [blade_mul_blade, h, BitVec.xor_self, Algebra.algebraMap_eq_smul_one]
  rfl

theorem blade_gen_anticomm (g : Fin n → R) {i j : Fin n} (h : i ≠ j) :
    blade g (gen i) * blade g (gen j) + blade g (gen j) * blade g (gen i) = 0 := by
  have h' := (bladeProduct_gen_anticomm g h).2
  simp only [bladeProduct] at h'
  rw [blade_mul_blade, blade_mul_blade, h', BitVec.xor_comm (gen j), neg_smul, neg_add_cancel]

/-- The square of a sum of anticommuting elements is the sum of the squares. -/
theorem sq_sum_of_anticomm {ι A : Type*} [DecidableEq ι] [Ring A] (f : ι → A)
    (h : ∀ i j, i ≠ j → f i * f j + f j * f i = 0) (s : Finset ι) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = ∑ i ∈ s, f i * f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hc : f i * (∑ j ∈ s, f j) + (∑ j ∈ s, f j) * f i = 0 := by
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      exact sum_eq_zero fun j hj => h i j fun e => hi (e ▸ hj)
    rw [sum_insert hi, sum_insert hi, ← ih, add_mul, mul_add, mul_add]
    rw [show ∀ a b c d : A, a + b + (c + d) = a + (b + c) + d by intros; abel, hc, add_zero]

theorem vec_sq (g : Fin n → R) (v : Fin n → R) :
    vec g v * vec g v = algebraMap R _ (diagForm g v) := by
  rw [vec_apply, sq_sum_of_anticomm, diagForm_apply, map_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [smul_mul_smul_comm, blade_gen_sq, Algebra.smul_def, ← map_mul, mul_comm]
  · intro i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v j), ← smul_add,
      blade_gen_anticomm g hij, smul_zero]

/-- The algebra map from Mathlib's Clifford algebra given by its universal property. -/
def toMultivector (g : Fin n → R) : CliffordAlgebra (diagForm g) →ₐ[R] Multivector g :=
  CliffordAlgebra.lift (diagForm g) ⟨vec g, vec_sq g⟩

@[simp] theorem toMultivector_ι (g : Fin n → R) (v : Fin n → R) :
    toMultivector g (CliffordAlgebra.ι _ v) = vec g v := by
  simp [toMultivector]

/-- Product of the `f i` over the bits `i < k` of `a`, in increasing order. -/
def orderedProd {A : Type*} [Monoid A] (f : Fin n → A) (a : BitVec n) : ℕ → A
  | 0 => 1
  | k + 1 => orderedProd f a k * if h : k < n then if a.getLsbD k then f ⟨k, h⟩ else 1 else 1

theorem orderedProd_congr {A : Type*} [Monoid A] (f : Fin n → A) {a b : BitVec n} {k : ℕ}
    (h : ∀ i < k, a.getLsbD i = b.getLsbD i) : orderedProd f a k = orderedProd f b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [orderedProd]
    rw [ih fun i hi => h i (hi.trans k.lt_succ_self), h k k.lt_succ_self]

/-- The element of Mathlib's Clifford algebra that mask `a` stands for. -/
def cliffordBlade (g : Fin n → R) (a : BitVec n) : CliffordAlgebra (diagForm g) :=
  orderedProd (fun i => CliffordAlgebra.ι (diagForm g) (Pi.single i 1)) a n

/-- The bits of `a` below `k`. -/
def lowBits (a : BitVec n) (k : ℕ) : BitVec n := (a.setWidth k).setWidth n

theorem getLsbD_lowBits (a : BitVec n) (k i : ℕ) :
    (lowBits a k).getLsbD i = (decide (i < n) && (decide (i < k) && a.getLsbD i)) := by
  simp [lowBits, BitVec.getLsbD_setWidth]

theorem coeff_lowBits_gen (g : Fin n → R) (a : BitVec n) (k : Fin n) :
    coeff g (lowBits a k) (gen k) = 1 := by
  have h1 : swaps (lowBits a k) (gen k) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right ?_
    rintro ⟨hji, hi, hj⟩
    simp only [getLsbD_lowBits, getLsbD_gen, Bool.and_eq_true, decide_eq_true_eq] at hi hj
    subst hj
    exact absurd hi.2.1 (not_lt_of_gt hji)
  have h2 : metricFactor g (lowBits a k &&& gen k) = 1 := by
    refine prod_eq_one fun i _ => ite_eq_right ?_
    simp only [BitVec.getLsbD_and, getLsbD_lowBits, getLsbD_gen, Bool.and_eq_true,
      decide_eq_true_eq]
    rintro ⟨⟨-, hi, -⟩, rfl⟩
    exact lt_irrefl _ hi
  simp [coeff, h1, h2]

theorem orderedProd_blade (g : Fin n → R) (a : BitVec n) (k : ℕ) (hk : k ≤ n) :
    orderedProd (fun i => blade g (gen i)) a k = blade g (lowBits a k) := by
  induction k with
  | zero =>
    have : lowBits a 0 = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [getLsbD_lowBits]
    rw [this]; rfl
  | succ k ih =>
    have hkn : k < n := hk
    simp only [orderedProd, hkn, dite_eq_left]
    rw [ih hkn.le]
    cases hb : a.getLsbD k
    · simp only [Bool.false_eq_true, ite_false, mul_one]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [getLsbD_lowBits]
      rcases lt_trichotomy i k with h | h | h
      · simp [h, h.trans k.lt_succ_self]
      · subst h; simp [hb]
      · simp [not_lt_of_gt h, show ¬ i < k + 1 by omega]
    · simp only [ite_true]
      have hc := coeff_lowBits_gen g a ⟨k, hkn⟩
      simp only at hc
      rw [blade_mul_blade, hc, one_smul]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hg := getLsbD_gen (⟨k, hkn⟩ : Fin n) ⟨i, hi⟩
      simp only [Fin.mk.injEq] at hg
      simp only [BitVec.getLsbD_xor, getLsbD_lowBits, hg]
      rcases lt_trichotomy i k with h | h | h
      · simp [h, h.trans k.lt_succ_self, h.ne']
      · subst h; simp [hb, hi]
      · simp [not_lt_of_gt h, show ¬ i < k + 1 by omega, h.ne]

theorem map_orderedProd {A B : Type*} [Monoid A] [Monoid B] (φ : A →* B) (f : Fin n → A)
    (a : BitVec n) (k : ℕ) :
    φ (orderedProd f a k) = orderedProd (fun i => φ (f i)) a k := by
  induction k with
  | zero => simp [orderedProd]
  | succ k ih => simp only [orderedProd, map_mul, ih]; split_ifs <;> simp

/-- Ordered generator products are sent to basis blades. -/
theorem toMultivector_cliffordBlade (g : Fin n → R) (a : BitVec n) :
    toMultivector g (cliffordBlade g a) = blade g a := by
  have h := map_orderedProd (toMultivector g : _ →* Multivector g)
    (fun i => CliffordAlgebra.ι (diagForm g) (Pi.single i 1)) a n
  simp only [MonoidHom.coe_ofClass, toMultivector_ι, vec_single] at h
  rw [cliffordBlade, h, orderedProd_blade g a n le_rfl]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [getLsbD_lowBits, hi]

section Span

variable {A : Type*} [Ring A] [Algebra R A] (g : Fin n → R) (f : Fin n → A)

theorem gen_mul_orderedProd_of_le (anti : ∀ i j, i ≠ j → f i * f j = -(f j * f i))
    (a : BitVec n) (i : Fin n) (k : ℕ) (hk : k ≤ i) :
    ∃ r : R, f i * orderedProd f a k = r • (orderedProd f a k * f i) := by
  induction k with
  | zero => exact ⟨1, by simp [orderedProd]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (Nat.le_of_succ_le hk)
    have hkn : k < n := lt_of_lt_of_le hk i.2.le
    simp only [orderedProd, hkn, dite_eq_left]
    split_ifs
    · refine ⟨-r, ?_⟩
      have hne : i ≠ ⟨k, hkn⟩ := fun e => by simp [e] at hk
      rw [← mul_assoc, hr, smul_mul_assoc, mul_assoc, anti i _ hne, mul_neg, smul_neg, neg_smul,
        mul_assoc]
    · exact ⟨r, by simpa using hr⟩

theorem gen_mul_orderedProd (sq : ∀ i, f i * f i = algebraMap R A (g i))
    (anti : ∀ i j, i ≠ j → f i * f j = -(f j * f i)) (a : BitVec n) (i : Fin n) (k : ℕ)
    (hik : i < k) (hk : k ≤ n) :
    ∃ r : R, f i * orderedProd f a k = r • orderedProd f (gen i ^^^ a) k := by
  induction k with
  | zero => exact absurd hik (Nat.not_lt_zero _)
  | succ k ih =>
    have hkn : k < n := hk
    have hg := getLsbD_gen i ⟨k, hkn⟩
    simp only [Fin.ext_iff] at hg
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with h | h
    · obtain ⟨r, hr⟩ := ih h hkn.le
      refine ⟨r, ?_⟩
      have hb : (gen i ^^^ a).getLsbD k = a.getLsbD k := by
        simp [hg, h.ne]
      simp only [orderedProd, hb]
      rw [← mul_assoc, hr, smul_mul_assoc]
    · obtain ⟨r, hr⟩ := gen_mul_orderedProd_of_le (R := R) f anti a i k h.ge
      have hi : (⟨k, hkn⟩ : Fin n) = i := Fin.ext h.symm
      have hb : (gen i ^^^ a).getLsbD k = !a.getLsbD k := by simp [hg, h]
      have hlow : orderedProd f (gen i ^^^ a) k = orderedProd f a k := by
        refine orderedProd_congr f fun j hj => ?_
        have := getLsbD_gen i ⟨j, hj.trans hkn⟩
        simp only [Fin.ext_iff] at this
        simp [this, show (i : ℕ) ≠ j by omega]
      simp only [orderedProd, hkn, dite_eq_left, hb, hlow, hi]
      cases a.getLsbD k
      · exact ⟨r, by simpa using hr⟩
      · refine ⟨r * g i, ?_⟩
        simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, mul_one]
        rw [← mul_assoc, hr, smul_mul_assoc, mul_assoc, sq, ← Algebra.commutes,
          ← Algebra.smul_def, smul_smul]

end Span

/-- Linear combination of the ordered generator products. -/
def ofMultivector (g : Fin n → R) : Multivector g →ₗ[R] CliffordAlgebra (diagForm g) where
  toFun x := ∑ a, x a • cliffordBlade g a
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' r x := by simp [mul_smul, smul_sum]

theorem ofMultivector_apply (g : Fin n → R) (x : Multivector g) :
    ofMultivector g x = ∑ a, x a • cliffordBlade g a := rfl

theorem toMultivector_ofMultivector (g : Fin n → R) (x : Multivector g) :
    toMultivector g (ofMultivector g x) = x := by
  simp only [ofMultivector_apply, map_sum, map_smul, toMultivector_cliffordBlade, sum_smul_blade]

theorem ofMultivector_blade (g : Fin n → R) (a : BitVec n) :
    ofMultivector g (blade g a) = cliffordBlade g a := by
  rw [ofMultivector_apply, sum_eq_single a] <;> simp +contextual [blade_apply]

theorem diagForm_isOrtho (g : Fin n → R) {i j : Fin n} (h : i ≠ j) :
    (diagForm g).IsOrtho (Pi.single i 1) (Pi.single j 1) := by
  rw [QuadraticMap.isOrtho_def]
  simp only [diagForm_apply, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hi : k = i <;> by_cases hj : k = j
  · exact absurd (hi.symm.trans hj) h
  all_goals simp [hi, hj, h, h.symm]

theorem diagForm_single (g : Fin n → R) (i : Fin n) : diagForm g (Pi.single i 1) = g i := by
  rw [diagForm_apply, sum_eq_single i] <;> simp +contextual

theorem ofMultivector_surjective (g : Fin n → R) : Function.Surjective (ofMultivector g) := by
  have hgen : ∀ (i : Fin n) (x : Multivector g),
      CliffordAlgebra.ι (diagForm g) (Pi.single i 1) * ofMultivector g x ∈
        LinearMap.range (ofMultivector g) := by
    intro i x
    rw [ofMultivector_apply, mul_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    obtain ⟨r, hr⟩ := gen_mul_orderedProd g
      (fun i => CliffordAlgebra.ι (diagForm g) (Pi.single i 1))
      (fun i => by rw [CliffordAlgebra.ι_sq_scalar, diagForm_single])
      (fun i j h => CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (diagForm_isOrtho g h))
      a i n i.2 le_rfl
    rw [mul_smul_comm, cliffordBlade, hr]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨blade g (gen i ^^^ a), ?_⟩)
    exact ofMultivector_blade g _
  intro x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine ⟨r • blade g 0, ?_⟩
    have h0 : cliffordBlade g 0 = 1 := by
      have : ∀ k, orderedProd (fun i => CliffordAlgebra.ι (diagForm g) (Pi.single i 1))
          (0#n) k = 1 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp [orderedProd, ih]
      exact this n
    rw [map_smul, ofMultivector_blade, h0, Algebra.algebraMap_eq_smul_one]
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | ι_mul x v hx =>
    obtain ⟨u, rfl⟩ := hx
    have hv : v = ∑ i, v i • (Pi.single i 1 : Fin n → R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, sum_mul]
    refine Submodule.sum_mem (LinearMap.range (ofMultivector g)) fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hgen i u)

/-- The dense bitmask algebra is Mathlib's Clifford algebra of the diagonal form. -/
noncomputable def cliffordEquiv (g : Fin n → R) :
    CliffordAlgebra (diagForm g) ≃ₐ[R] Multivector g :=
  AlgEquiv.ofBijective (toMultivector g) <| by
    refine ⟨fun x y h => ?_, fun m => ⟨_, toMultivector_ofMultivector g m⟩⟩
    obtain ⟨u, rfl⟩ := ofMultivector_surjective g x
    obtain ⟨v, rfl⟩ := ofMultivector_surjective g y
    rw [toMultivector_ofMultivector, toMultivector_ofMultivector] at h
    rw [h]

@[simp] theorem cliffordEquiv_ι (g : Fin n → R) (v : Fin n → R) :
    cliffordEquiv g (CliffordAlgebra.ι _ v) = vec g v := toMultivector_ι g v

theorem cliffordEquiv_cliffordBlade (g : Fin n → R) (a : BitVec n) :
    cliffordEquiv g (cliffordBlade g a) = blade g a := toMultivector_cliffordBlade g a

/-- The bitmask algorithm computes the product of basis blades in Mathlib's Clifford algebra. -/
theorem cliffordBlade_mul (g : Fin n → R) (a b : BitVec n) :
    cliffordBlade g a * cliffordBlade g b = coeff g a b • cliffordBlade g (a ^^^ b) := by
  apply (cliffordEquiv g).injective
  simp only [map_mul, map_smul, cliffordEquiv_cliffordBlade, blade_mul_blade]

end Cowboy
