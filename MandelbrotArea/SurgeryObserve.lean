module

public import MandelbrotArea.SurgeryDetector
import Mathlib.Data.Nat.Log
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
# A logarithmic size signal for zeros on parameter disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

namespace Detector

@[expose] public def depth (n b : ℕ) := b + Nat.clog 2 (n+1) * 3

/-- Read Taylor coefficients of the full dynamical derivative composed
with a parameter disk. -/
@[expose] public def observe (n b : ℕ) (f : ℂ → ℂ) :=
  signal (fun z ↦ dyn (f z) n) (depth n b)

public lemma price (n b : ℕ) :
    (2:ℝ)^b * ((n:ℝ)+1)^3 ≤ 2^depth n b := by
  have h : (n:ℝ)+1 ≤ (2:ℝ)^Nat.clog 2 (n+1) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (n+1)
  rw [depth,pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)

variable {b : ℕ}

public theorem control (s : f 0 ∉ attracting) (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (t : ∀ z ∈ ball (0:ℂ) 1, ‖dyn (f z) n‖ ≤ (2:ℝ)^b) :
    Control (fun z ↦ dyn (f z) n) (depth n b) := by
  have d : AnalyticOnNhd ℂ (fun z ↦ dyn (f z) n) (closedBall 0 1) :=
    fun z m ↦ (dyn_analytic _ _).comp (a z m)
  have e := no_short_of_out s n
  have y : ∀ z ∈ closedBall (0:ℂ) 1, ‖dyn (f z) n‖ ≤ (2:ℝ)^b := by
    have v : MapsTo (fun z ↦ ‖dyn (f z) n‖) (ball (0:ℂ) 1) (Iic ((2:ℝ)^b)) :=
      fun z m ↦ t z m
    have h := v.closure_of_continuousOn (d.continuousOn.norm.mono closure_ball_subset_closedBall)
    rw [closure_ball _ one_ne_zero,isClosed_Iic.closure_eq] at h
    exact fun _ z ↦ h z
  refine ⟨d,e.nonzero,fun z m ↦ (y z m).trans ?_⟩
  have v := mul_le_mul_of_nonneg_left (cubic e) (by positivity : 0 ≤ (2:ℝ)^b)
  rw [mul_one,← mul_assoc] at v
  exact v.trans (mul_le_mul_of_nonneg_right (price n b) (norm_nonneg _))

public theorem finds (s : f 0 ∉ attracting) (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (t : ∀ z ∈ ball (0:ℂ) 1, ‖dyn (f z) n‖ ≤ (2:ℝ)^b)
    (u : ‖w‖ ≤ 1/32) (h : dyn (f w) n = 0) :
    observe n b f :=
  (control s a t).complete u h

public theorem detects (s : f 0 ∉ attracting) (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (t : ∀ z ∈ ball (0:ℂ) 1, ‖dyn (f z) n‖ ≤ (2:ℝ)^b)
    (h : observe n b f) :
    ∃ w, ‖w‖ < 1/4 ∧ dyn (f w) n = 0 :=
  (control s a t).sound h

public theorem coverage (s : c ∉ attracting) (b : ℕ)
    (h : ∃ᶠ n in atTop, ∃ f, diskAt f c n ((2:ℝ)^b) ∧
      AnalyticOnNhd ℂ f (closedBall 0 1) ∧ observe n b f) : Ample c := by
  refine region_coverage s (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b))
    (by norm_num : (1:ℝ)/4 < 1) (h.mono ?_)
  rintro n ⟨f,d,a,u⟩
  have t (z) (m : z ∈ ball (0:ℂ) 1) : ‖dyn (f z) n‖ ≤ (2:ℝ)^b := by
    rw [← tail_zero]
    exact d.2.2.2 m 0 (Nat.zero_le _)
  exact ⟨f,d,detects (by rwa [d.2.2.1]) a t u⟩

end Detector

end
end MandelbrotArea.Periods.Surgery
