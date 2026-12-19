module

public import MandelbrotArea.RadialSumCandidateFourEquation
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Complex.AbsMax

/-!
# A uniform disk covering test for moving polynomial roots
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

/-- A linear approximation that strictly dominates twice the residual
on the closed disk forces a zero. -/
public theorem zero (hr : 0 < r) (h : DifferentiableOn ℂ f (closedBall 0 r))
    (v : ∀ t : ℂ, ‖t‖ ≤ r → ‖f t-a*t‖ ≤ B) (u : 2*B < ‖a‖*r) :
    ∃ t : ℂ, ‖t‖ ≤ r ∧ f t = 0 := by
  by_contra! q
  have p : (0:ℂ) ∈ closure (ball 0 r) := subset_closure (mem_ball_self hr)
  rw [← closure_ball 0 hr.ne'] at h
  have b : ∀ t ∈ closure (ball 0 r), f t ≠ 0 := by
    rw [closure_ball 0 hr.ne']
    exact fun t e ↦ q t (mem_closedBall_zero_iff.mp e)
  obtain ⟨z,hz,m⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨_,mem_ball_self hr⟩ (h.diffContOnCl.inv b)
  have s := b z (frontier_subset_closure hz)
  rw [frontier_ball _ hr.ne',mem_sphere_zero_iff_norm] at hz
  have n : ‖f z‖ ≤ ‖f 0‖ := by
    have e : ‖(f 0)⁻¹‖ ≤ ‖(f z)⁻¹‖ := m p
    rw [norm_inv,norm_inv] at e
    exact (inv_le_inv₀ (norm_pos_iff.mpr (b _ p)) (norm_pos_iff.mpr s)).mp e
  have l : ‖f 0‖ ≤ B := by simpa using v 0 (by simpa using hr.le)
  have e := norm_sub_norm_le (a*z) (f z)
  rw [norm_mul,hz,norm_sub_rev] at e
  linarith [v z hz.le]

/-- Recentring removes the leading angular error of a quadratic image
of the unit disk. -/
@[expose] public def shift (u v : ℂ) := conj v * u / conj u

public lemma norm_shift {u v : ℂ} (a : u ≠ 0) : ‖shift u v‖ = ‖v‖ := by
  rw [shift,norm_div,norm_mul,Complex.norm_conj,Complex.norm_conj,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr a)]

private lemma circle {u v : ℂ} (a : u ≠ 0) (h : ‖z‖ = 1) :
    ‖u*z + (v*z^2 - shift u v)‖^2 ≤ ‖u‖^2 + 4*‖v‖^2 := by
  have s : z*conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; norm_num
  have e : u*z*conj (v*z^2-shift u v) =
      u*conj v*conj z-conj (u*conj v*conj z) := by
    simp only [shift,map_sub,map_mul,map_pow,map_div₀,starRingEnd_self_apply]
    field_simp
    linear_combination u * conj v * conj z * s
  have t := norm_sub_le (v*z^2) (shift u v)
  rw [norm_mul,norm_pow,h,norm_shift a] at t
  rw [Complex.sq_norm,Complex.normSq_add,e,Complex.sub_re,Complex.conj_re,sub_self,
    Complex.normSq_eq_norm_sq,norm_mul,h,mul_one,Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (v*z^2-shift u v)]

public theorem disk {u v : ℂ} (a : u ≠ 0) (h : ‖z‖ ≤ 1)
    (p : 0 ≤ B) (b : ‖u‖^2+4*‖v‖^2 ≤ B^2) :
    ‖u*z + (v*z^2 - shift u v)‖ ≤ B := by
  let F := fun x ↦ u*x + (v*x^2-shift u v)
  have d : DifferentiableOn ℂ F (closure (ball 0 1)) := by unfold F; fun_prop
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball d.diffContOnCl
    (fun t e ↦ ?_) (z:=z) (by rwa [closure_ball _ one_ne_zero,mem_closedBall_zero_iff])
  rw [frontier_ball _ one_ne_zero,mem_sphere_zero_iff_norm] at e
  exact le_of_sq_le_sq ((circle a e).trans b) p

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
