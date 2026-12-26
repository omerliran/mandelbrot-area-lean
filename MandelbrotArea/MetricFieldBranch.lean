module

public import MandelbrotArea.MetricFieldBasic

/-!
# Logarithmic density in a centered local coordinate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U : Set ℂ} {P : ℂ → ℂ} {z : ℂ}

public theorem Projection.log_branch (p₀ : Projection U P) (o : IsOpen U) (i : z ∈ U) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v z ∧ v z = 0 ∧ deriv v z ≠ 0 ∧
      density P z = 2 * ‖deriv v z‖ ∧ logDensity P =ᶠ[𝓝 z] chartLog v := by
  obtain ⟨v,a,e,n,h⟩ := p₀.centered o i
  refine ⟨v,a,e,n,?_,?_⟩
  · simpa [diskDensity,e] using h.self_of_nhds
  have j : v z ∈ disk := e.symm ▸ center_disk
  filter_upwards [h,a.continuousAt.eventually (open_disk.eventually_mem j),
    a.deriv.continuousAt.eventually_ne n] with x m b q
  rw [logDensity,chartLog,m,Real.log_mul (diskDensity_pos b).ne' (norm_ne_zero_iff.mpr q),
    diskDensity,Real.log_div two_ne_zero (disk_gap b).ne',sub_add_eq_add_sub]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
