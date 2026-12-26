module

public import MandelbrotArea.ClosedChartBasic

/-!
# Restricting a disk map to a smaller closed disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U : Set ℂ} {f : ℂ → ℂ} {r : ℝ}

public theorem DiskMap.closed_scale (d : DiskMap f U) (p : 0 < r) (l : r < 1) :
    ClosedChart (fun z => f ((r:ℂ)*z)) (f '' closedBall 0 r) := by
  let S : ℂ → ℂ := fun z => (r:ℂ) * z
  have nz : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have nr : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg p.le]
  have sub : MapsTo S (ball 0 (1/r)) disk := by
    intro z hz
    unfold S
    rw [disk, mem_ball_zero_iff, norm_mul, nr, mul_comm]
    exact (lt_div_iff₀ p).mp (mem_ball_zero_iff.mp hz)
  have reg : AnalyticOnNhd ℂ S (ball 0 (1/r)) :=
    fun _ _ => analyticAt_const.mul analyticAt_id
  have inj : InjOn S (ball 0 (1/r)) := fun _ _ _ _ h => mul_left_cancel₀ nz h
  change ClosedChart (f ∘ S) _
  refine ⟨⟨1/r, (one_lt_div p).mpr l, d.analytic.comp reg sub, d.bij.injOn.comp inj sub⟩, ?_⟩
  rw [image_comp]
  apply congrArg (Set.image f)
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    unfold S
    rw [mem_closedBall_zero_iff, norm_mul, nr]
    exact mul_le_of_le_one_right p.le (mem_closedBall_zero_iff.mp hz)
  · intro z hz
    refine ⟨z / (r:ℂ), ?_, mul_div_cancel₀ z nz⟩
    rw [mem_closedBall_zero_iff, norm_div, nr, div_le_one p]
    exact mem_closedBall_zero_iff.mp hz

end MandelbrotArea.Periods.Renorm.Coverage.Surface
