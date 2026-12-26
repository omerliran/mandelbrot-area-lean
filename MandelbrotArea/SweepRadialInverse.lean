module

public import MandelbrotArea.SweepRadialBasic

/-!
# Radial coordinates from the inverse of a closed mark chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {K D : Set ℂ} {C : ℂ → ℂ}

public theorem ClosedChart.radial_at (d : ClosedChart C D)
    (p : ∀ y ∈ ball (0 : ℂ) 1, C y ∉ K →
      ∀ t : ℝ, t ∈ Ioc 0 1 → C ((t:ℂ) * y) ∉ K) :
    RadialAt K (C 0) := by
  have zero : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have center := d.restrict.bij.mapsTo zero
  have inv : LeftInvOn C (invFunOn C disk) (interior D) :=
    d.restrict.bij.invOn_invFunOn.2
  have reg := d.restrict.inverse _ center
  refine ⟨invFunOn C disk, C, _, 1, inv.injOn.deriv_ne_zero isOpen_interior center reg,
    one_pos, reg.differentiableAt.hasDerivAt, d.restrict.bij.invOn_invFunOn.1 zero,
    ?_, d.restrict.analytic.continuousOn, p⟩
  filter_upwards [isOpen_interior.mem_nhds center] with y hy
  exact inv hy

end MandelbrotArea.Periods.Renorm.Coverage.Surface
