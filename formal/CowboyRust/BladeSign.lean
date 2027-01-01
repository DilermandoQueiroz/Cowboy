module

public import Cowboy.Sequential
public import CowboyRust.CowboyCore

/-!
# The core's `blade_sign` computes the coefficient of the blade product

`CowboyRust.CowboyCore` is the translation of `crates/cowboy-core/src/blade_sign.rs` to Lean by Charon
and Aeneas. The theorem is about that translation, so it also relies on both tools and on the Rust
compiler.
-/

@[expose] public section

namespace CowboyRust

open Aeneas Aeneas.Std Result ControlFlow Error
open Finset (range)
open Cowboy

/-- The metric slice as a function on axis indices. -/
def metricFn (metric : Slice Std.I8) (i : ℕ) : ℤ := (metric.val[i]!).val

/-- Loop invariant at axis `i`. -/
def Inv (metric : Slice Std.I8) (a b : Std.U32) (s : Std.I8 × Bool × Std.Usize) : Prop :=
  s.2.2.val ≤ metric.length ∧
  s.2.1 = oddBelow b.bv.getLsbD s.2.2.val ∧
  s.1.val = ∏ k ∈ range s.2.2.val, axisFactor (metricFn metric) a.bv.getLsbD b.bv.getLsbD k ∧
  -1 ≤ s.1.val ∧ s.1.val ≤ 1

theorem bit_test (a x : Std.U32) (i : ℕ) (h : x.val = (a.val >>> i) &&& 1) :
    x = 1#u32 ↔ a.bv.getLsbD i = true := by
  change _ ↔ a.val.testBit i = true
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at h
  constructor
  · intro hx; subst hx; simpa using h.symm
  · intro hx; rw [hx] at h; scalar_tac

theorem mul_unit_bounds {c g : ℤ} (hc : -1 ≤ c ∧ c ≤ 1) (hg : -1 ≤ g ∧ g ≤ 1) :
    -1 ≤ c * g ∧ c * g ≤ 1 := by
  constructor <;> nlinarith

theorem loop_spec (metric : Slice Std.I8) (a b : Std.U32) (hlen : metric.length ≤ 32)
    (hm : ∀ i < metric.length, -1 ≤ metricFn metric i ∧ metricFn metric i ≤ 1) :
    cowboy_core.blade_sign.blade_sign_loop metric a b 1#i8 false 0#usize ⦃ c =>
      c.val = ∏ k ∈ range metric.length,
        axisFactor (metricFn metric) a.bv.getLsbD b.bv.getLsbD k ⦄ := by
  unfold cowboy_core.blade_sign.blade_sign_loop
  apply loop.spec_decr_nat (fun s => metric.length - s.2.2.val) (Inv metric a b)
  · rintro ⟨c, odd, i⟩ ⟨hi, hodd, hc, hlo, hhi⟩
    simp only at hi hodd hc hlo hhi
    unfold cowboy_core.blade_sign.blade_sign_loop.body
    simp only
    split
    · rename_i hlt
      have hlt' : i.val < metric.length := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have ha := bit_test a i3 i.val (by simp [hi3, hi2])
      have hb := bit_test b i5 i.val (by simp [hi5, hi4])
      have hg := hm i.val hlt'
      simp only [ha, hb]
      have hnext : oddBelow b.bv.getLsbD (i.val + 1) = (odd ^^ b.bv.getLsbD i.val) := by
        rw [hodd]; rfl
      have hneg : (if odd = true then -. c else ok c) ⦃ c2 =>
            c2.val = c.val * (if oddBelow b.bv.getLsbD i.val then -1 else 1) ∧
              -1 ≤ c2.val ∧ c2.val ≤ 1 ⦄ := by
        rw [← hodd]
        cases odd
        · simp; omega
        · simp only [ite_true]
          step as ⟨c2, hc2⟩
          omega
      apply WP.spec_bind (Pₘ := fun c' : Std.I8 =>
        c'.val = c.val * axisFactor (metricFn metric) a.bv.getLsbD b.bv.getLsbD i.val ∧
          -1 ≤ c'.val ∧ c'.val ≤ 1)
      · cases hab : a.bv.getLsbD i.val
        · simp [axisFactor, hab]; omega
        · simp only [ite_true]
          apply WP.spec_bind hneg
          rintro c2 ⟨h1, h2⟩
          cases hbb : b.bv.getLsbD i.val
          · simp [axisFactor, hab, hbb, h1] at h2 ⊢
            exact h2
          · simp only [ite_true]
            step as ⟨i6, hi6⟩
            have hi6' : i6.val = metricFn metric i.val := by simp [metricFn, hi6, hlt']
            have hbd := mul_unit_bounds h2 (hi6' ▸ hg)
            step as ⟨c3, hc3⟩
            refine ⟨?_, by rw [hc3]; exact hbd⟩
            rw [hc3, h1, hi6']
            simp [axisFactor, hab, hbb]
      · rintro c' ⟨h1, h2⟩
        apply WP.spec_bind (Pₘ := fun o : Bool => o = oddBelow b.bv.getLsbD (i.val + 1))
        · rw [hnext]
          cases b.bv.getLsbD i.val <;> cases odd <;> simp
        · intro o ho
          step as ⟨i6, hi6⟩
          refine ⟨⟨by change i6.val ≤ _; omega, by change o = oddBelow _ i6.val; rw [hi6]; exact ho,
            ?_, h2.1, h2.2⟩, by omega⟩
          change c'.val = ∏ k ∈ range i6.val, _
          rw [hi6, Finset.prod_range_succ, h1, hc]
    · rename_i hge
      have : i.val = metric.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hc, this]
  · simp [Inv, oddBelow]

/-- The translated `blade_sign` terminates, does not panic, and returns `coeff`, for every metric of at
most 32 axes with entries -1, 0 or 1. The masks can be any `u32`: bits at or above the number of axes
are ignored, which is what `setWidth` says. -/
theorem blade_sign_spec (metric : Slice Std.I8) (a b : Std.U32) (hlen : metric.length ≤ 32)
    (hm : ∀ i < metric.length,
      metricFn metric i = -1 ∨ metricFn metric i = 0 ∨ metricFn metric i = 1) :
    ∃ c, cowboy_core.blade_sign.blade_sign metric a b = ok c ∧
      c.val = coeff (fun i : Fin metric.length => metricFn metric i)
        (a.bv.setWidth metric.length) (b.bv.setWidth metric.length) := by
  have h := loop_spec metric a b hlen fun i hi => by rcases hm i hi with h | h | h <;> omega
  change WP.spec (cowboy_core.blade_sign.blade_sign metric a b) _ at h
  cases hr : cowboy_core.blade_sign.blade_sign metric a b <;> rw [hr] at h
  case ret c =>
    refine ⟨c, rfl, ((WP.spec_ok c).mp h).trans (coeff_eq_prod_axisFactor _ ?_ ?_).symm⟩ <;>
      intro i hi <;> simp [hi]
  all_goals simp at h

end CowboyRust
