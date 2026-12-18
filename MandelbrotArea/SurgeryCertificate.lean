module

public import MandelbrotArea.SurgeryTape
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Certified parameter charts from finite residual and root tests
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector

open Polynomial Renorm.Visits

variable {P : ℂ[X]} {T : Tape} {b : ℕ}

public lemma row (P : ℂ[X]) :
    MandelbrotArea.coeff (fun z ↦ P.eval z) = P.coeff :=
  funext fun j ↦ LocalSize.poly_coeff P j

public lemma entered (u : P.eval 0 ∉ attracting)
    (w : test n b P.coeff) : Detector.observe n b (fun z ↦ P.eval z) := by
  rw [← row] at w
  exact (test_correct (P.differentiable.analyticAt _) u _ _).mp w

public lemma Tape.Correct.sound (e : T.Correct P n b) (u : P.eval 0 ∉ attracting)
    (w : test n b P.coeff) :
    ∃ z, ‖z‖ < 1/4 ∧ dyn (P.eval z) n = 0 := by
  refine detects u (fun _ _ ↦ P.differentiable.analyticAt _) ?_ (entered u w)
  intro z m
  rw [← tail_zero]
  exact e.region (mem_ball_zero_iff.mp m).le 0 (Nat.zero_le _)

public lemma Tape.Correct.complete (e : T.Correct P n b) (u : P.eval 0 ∉ attracting)
    (q : ‖z‖ ≤ 1/32) (w : dyn (P.eval z) n = 0) : test n b P.coeff := by
  rw [← row]
  apply (test_correct (P.differentiable.analyticAt _) u _ _).mpr
  refine finds u (fun _ _ ↦ P.differentiable.analyticAt _) ?_ q w
  intro z m
  rw [← tail_zero]
  exact e.region (mem_ball_zero_iff.mp m).le 0 (Nat.zero_le _)

public theorem Tape.Correct.access (e : T.Correct P n b) (u : c ∉ attracting)
    (v : P.eval 0 = c) (i : InjOn (fun z ↦ P.eval z) (ball 0 1))
    (w : test n b P.coeff) : ∃ V, Access c V n (1/2) ((2:ℝ)^b) := by
  obtain ⟨z,y,q⟩ := e.sound (by rwa [v]) w
  obtain ⟨a,_,_,m⟩ := e.diskAt v i
  simpa only [show (1:ℝ)/4/(1/2)=1/2 by norm_num] using access_disk
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b)) (by norm_num : (1:ℝ)/4 < 1/2)
    (by norm_num) a i v m y q

@[expose] public def linear (c x : ℂ) := Polynomial.C c + Polynomial.C x * X

public lemma linear_zero (c x : ℂ) : (linear c x).eval 0 = c := by simp [linear]

public lemma linear_inj (c : ℂ) (u : x ≠ 0) :
    Injective (fun z ↦ (linear c x).eval z) := by
  intro z w t
  simp only [linear,eval_add,eval_mul,eval_C,eval_X,add_right_inj] at t
  exact mul_left_cancel₀ u t

/-- A finite certificate. Only the first 10 times the depth plus one
entries of the formal orbit and derivative rows are needed. -/
@[expose] public def passes (c : ℂ) (n b : ℕ) :=
  ∃ x ≠ 0, ∃ T : Tape, T.Correct (linear c x) n b ∧ test n b (linear c x).coeff

public theorem passes.access (e : passes c n b) (u : c ∉ attracting) :
    ∃ V, Access c V n (1/2) ((2:ℝ)^b) := by
  obtain ⟨x,d,_,p,q⟩ := e
  exact p.access u (linear_zero _ _) (linear_inj _ d).injOn q

public theorem passes.price (e : passes c n b) (u : c ∉ attracting) :
    ∃ V : ↑components, period V ≤ n ∧
      dist c (central V).val * jac V ≤ 4*(2:ℝ)^b := by
  obtain ⟨V,h⟩ := e.access u
  exact ⟨V,h.1,(h.score (by positivity) (by norm_num)).trans_eq (by ring)⟩

public theorem finite_coverage (u : c ∉ attracting) (b : ℕ)
    (h : ∃ᶠ n in atTop, passes c n b) : Ample c :=
  access_coverage u (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b)) (by norm_num : (1:ℝ)/2 < 1)
    (h.mono fun _ e ↦ e.access u)

public theorem finite_charts (u : c ∉ attracting) (b : ℕ)
    (h : ∃ᶠ n in atTop, passes c n b) :
    {V | Distortion.Chart c V (1/(16*(2:ℝ)^b)) (16*π)}.Infinite := by
  simpa only [show (4:ℝ)*(2^b/(1-1/2)^2)=16*2^b by ring] using
    access_charts u (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b)) (by norm_num : (1:ℝ)/2 < 1)
      (h.mono fun _ e ↦ e.access u)

end Detector

end
end MandelbrotArea.Periods.Surgery
