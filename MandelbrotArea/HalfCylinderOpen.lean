module

public import MandelbrotArea.HalfCylinderBasic
import MandelbrotArea.DiskCoverDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Ray.Dynamics.Multiple

/-!
# The strip projection is locally conformal and has open funnels
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {P : ℂ → ℂ} {L₀ R₀ z : ℂ}

public theorem Ends.onto (d : Ends L₀ R₀) (p₀ : Projection U P) :
    projectStrip P L₀ R₀ '' band 1 = U := by
  have e : EqOn (projectStrip P L₀ R₀) (P ∘ unchannel L₀ R₀) (band 1) :=
    fun _ i => d.project p₀ i
  rw [image_congr e, image_comp, d.reverse_chart.image_eq, p₀.onto]

public theorem Ends.project_simple (d : Ends L₀ R₀) (p₀ : Projection U P)
    (o : IsOpen U) (a : z ∈ band 1) :
    deriv (projectStrip P L₀ R₀) z ≠ 0 := by
  have e : projectStrip P L₀ R₀ =ᶠ[𝓝 z] P ∘ unchannel L₀ R₀ :=
    ((band_open 1).eventually_mem a).mono fun _ i => d.project p₀ i
  have b := d.to_disk a
  have f := p₀.analytic _ b
  have g := d.unchannel_reg _ a
  rw [e.deriv_eq, deriv_comp z f.differentiableAt g.differentiableAt]
  exact mul_ne_zero (p₀.sections.nonzero o b f (p₀.into b))
    (d.reverse_chart.injOn.deriv_ne_zero (band_open 1) a g)

public theorem Ends.funnel_open (d : Ends L₀ R₀) (p₀ : Projection U P)
    (o : IsOpen U) : IsOpen (funnel P L₀ R₀) := by
  rw [funnel, isOpen_iff_mem_nhds]
  rintro _ ⟨x, i, rfl⟩
  have a := band_thin (half_lt_self one_pos).le i
  rw [← (d.project_reg p₀ x a).hasStrictDerivAt.map_nhds_eq (d.project_simple p₀ o a)]
  exact Filter.image_mem_map ((band_open _).mem_nhds i)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
