module

public import MandelbrotArea.CoreComparison
public import MandelbrotArea.CubicVacancy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Uniform control from any fixed relative excess radius

The gap and the derivative cap are fixed in advance. No factor
depending on the period enters the score estimate.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

@[expose] public def SingleScale (c : ℂ) (H : ↑components) (δ : ℝ) :=
  Single c (central H).val ((1+δ) * dist c (central H).val) (period H-1)

public theorem single_estimate (p : 0 < δ) (q : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {H : ↑components}, c ∉ attracting →
      SingleScale c H δ → ‖dyn c (period H)‖ ≤ B →
      dist c (central H).val * jac H ≤ C := by
  obtain ⟨K,l,h⟩ := core_quotient (show 0 ≤ 4/δ+2 by positivity)
  have o := one_pos.trans_le l
  let A := 2+K*(1+δ/2)*B
  have y : 1 < A := by
    have t : 0 < K*(1+δ/2)*B := by positivity
    unfold A
    linarith only [t]
  refine ⟨Real.exp (2*Real.log A*(2/δ))*B,by positivity,?_⟩
  intro c H s u e
  let d := dist c (central H).val
  let r := (1+δ/2)*d
  have t : 0 < d := center_dist_pos s H
  have w : d < r := lt_mul_of_one_lt_left t (by linarith)
  have a : (central H).val ∈ ball c r := by rwa [mem_ball,dist_comm]
  have j : Core c ((1+δ)*d) r (δ*d/2) (4/δ+2) := by
    refine ⟨by positivity,?_,?_⟩
    · unfold r
      linarith
    unfold r
    field_simp
    linarith
  have b := h j s u (ball_subset_closedBall a)
  have m : K*r*‖quotient H c‖ ≤ A := by
    calc
      _ = K*(1+δ/2)*‖dyn c (period H)‖ := by
        rw [← quotient_modulus]
        unfold r d
        ring
      _ ≤ K*(1+δ/2)*B := mul_le_mul_of_nonneg_left e (by positivity)
      _ ≤ A := by unfold A; linarith
  have f : AnalyticOnNhd ℂ (quotient H) (ball c r) :=
    fun z _ ↦ (dyn_analytic z (period H)).dslope
  have i := compare_at_scale (L:=2/δ) (t.trans w) (mul_pos o (t.trans w)) y f b m a (by
    change d ≤ 2/δ*(r-d)
    unfold r
    field_simp
    linarith)
  rw [quotient_center] at i
  apply (mul_le_mul_of_nonneg_left i dist_nonneg).trans
  rw [mul_left_comm,quotient_modulus]
  exact mul_le_mul_of_nonneg_left e (Real.exp_pos _).le

public theorem single_coverage (s : c ∉ attracting) (p : 0 < δ) (q : 0 < B)
    (v : ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧
      SingleScale c H δ ∧ ‖dyn c (period H)‖ ≤ B) : Ample c := by
  obtain ⟨C,t,h⟩ := single_estimate p q
  apply infinite_scores (show 0 < C^2 by positivity)
  intro k
  have m := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨H,l,u,w⟩,d⟩ := (v.and_eventually m).exists
  exact l.not_gt (d H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le) (h s u w) 2))

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
