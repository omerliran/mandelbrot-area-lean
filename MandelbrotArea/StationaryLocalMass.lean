module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import MandelbrotArea.RimReturnExteriorMean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Local uniform convergence from vanishing mass

A closed disk about each point eventually supports the analytic maps.
The submean estimate on disks centered throughout its inner half then
controls all their values there by the mass on the original disk.
-/

open Set Filter Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

/-- For functions eventually analytic on each compact subset, vanishing
local integrals of their norms imply locally uniform convergence to zero. -/
public theorem local_mass {ι : Type} {l : Filter ι} {V : Set ℂ} {F : ι → ℂ → ℂ}
    (op : IsOpen V)
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) K)
    (g : ∀ K : Set ℂ, IsCompact K → K ⊆ V →
      Tendsto (fun i ↦ ∫ w in K, ‖F i w‖) l (𝓝 0)) :
    TendstoLocallyUniformlyOn F (fun _ ↦ (0:ℂ)) l V := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε ep x hx ↦ ?_
  obtain ⟨R,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  refine ⟨ball x (R/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos rp)),?_⟩
  have k := isCompact_closedBall x R
  have pos : 0 < (R/8)^2 * ε := by positivity
  filter_upwards [h _ k sub,(g _ k sub).eventually (gt_mem_nhds pos)] with i an small y hy
  have disk : closedBall y (4*(R/8)) ⊆ closedBall x R :=
    closedBall_subset_closedBall' (by linarith only [mem_ball.mp hy])
  have b := Ramified.Landing.FullPull.Exterior.submean (by positivity) disk an
    (an.continuousOn.integrableOn_compact k)
  rw [dist_zero_left]
  exact lt_of_mul_lt_mul_left (b.trans_lt small) (sq_nonneg _)

end MandelbrotArea.Periods.Stationary
