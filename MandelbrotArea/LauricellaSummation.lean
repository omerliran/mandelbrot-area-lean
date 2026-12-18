module

public import MandelbrotArea.LauricellaCauchy
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Summing the Cauchy integrals on an enlarged contour
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Metric
open scoped ComplexConjugate
variable {r : ℝ}

open MeasureTheory

public theorem kernel_integral (u : 1 < r)
    (p : AnalyticOnNhd ℂ f (closedBall 0 r)) (b : ∀ n, ‖taylor f n‖ ≤ 6) :
    HasSum (fun n ↦ ∮ z in C(0,r), kernel f n z) (∮ z in C(0,r), integrand f z) := by
  let γ := circleMap 0 r
  have hr := zero_lt_one.trans u
  have g : ∀ t, ‖γ t‖ = r := fun t ↦ (norm_circleMap_zero _ _).trans (abs_of_pos hr)
  have a : Continuous γ := continuous_circleMap _ _
  have d : Continuous (deriv γ) := by
    simp_rw [show deriv γ = fun t ↦ γ t * Complex.I from funext (deriv_circleMap _ _)]
    exact a.mul continuous_const
  have i := a.inv₀ (fun _ ↦ circleMap_ne_center hr.ne')
  have c : Continuous (fun t ↦ deriv f (γ t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (p _ (mem_closedBall_zero_iff.mpr (g t).le)).deriv.continuousAt.comp a.continuousAt
  have k (n) : Continuous (fun t ↦ kernel f n (γ t)) :=
    continuous_const.mul ((i.pow n).mul c)
  let A := fun t ↦ ‖deriv γ t‖*6*‖deriv f (γ t)‖
  have y : Continuous A := (d.norm.mul continuous_const).mul c.norm
  have w := inv_lt_one_of_one_lt₀ u
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (μ:=volume)
    (F:=fun n t ↦ deriv γ t • kernel f n (γ t)) (f:=fun t ↦ deriv γ t • integrand f (γ t))
    (fun n t ↦ A t * r⁻¹^n) (fun n ↦ (d.smul (k n)).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro n
    refine Eventually.of_forall fun t _ ↦ ?_
    simp only [norm_smul,kernel,norm_mul,Complex.norm_conj,norm_pow,norm_inv,g]
    have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (b n)
      (show 0 ≤ r⁻¹^n * ‖deriv f (γ t)‖ by positivity)) (norm_nonneg (deriv γ t))
    exact m.trans_eq (by unfold A;ring)
  · exact Eventually.of_forall fun t _ ↦
      (summable_geometric_of_lt_one (inv_pos.mpr hr).le w).mul_left _
  · simp_rw [tsum_mul_left]
    exact (y.mul continuous_const).intervalIntegrable _ _
  · exact Eventually.of_forall fun t _ ↦ HasSum.const_smul _
      (kernel_sum (p.differentiableOn.mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall u.le))) (show 1 < ‖γ t‖ by rw [g];exact u))

public theorem integral_energy (u : 1 < r)
    (p : AnalyticOnNhd ℂ f (closedBall 0 r)) (b : ∀ n, ‖taylor f n‖ ≤ 6)
    {V : ℝ} (e : HasSum (energy f) V) :
    (∮ z in C(0,r), integrand f z) = 2 * Complex.I * V := by
  have h := kernel_integral u p b
  simp_rw [moment_eq (zero_lt_one.trans u) p] at h
  exact h.unique ((Complex.hasSum_ofReal.mpr e).mul_left _)

public lemma integrand_analytic (p : AnalyticOnNhd ℂ f unit) :
    AnalyticOnNhd ℂ (integrand f) unit := by
  intro z e
  have v : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp e
  have u : z ≠ 0 := norm_ne_zero_iff.mp (by rw [v];exact one_ne_zero)
  have h : conj z⁻¹ ∈ unit := by
    rw [unit,mem_sphere_zero_iff_norm,Complex.norm_conj,norm_inv,v,inv_one]
  exact (p z e).deriv.mul ((p _ h).conj_conj.comp (analyticAt_id.inv u))

end
end MandelbrotArea.Lauricella
