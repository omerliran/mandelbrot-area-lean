module

public import MandelbrotArea.RailChartBasic

/-!
# The transition between two rail charts on their overlap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {K K' : Set ℝ} {F H : ℂ → ℂ}

public theorem RailChart.transition (l : RailChart K F) (r₀ : RailChart K' H) :
    let D := rowBand K ∩ F ⁻¹' (H '' rowBand K')
    let f := invFunOn H (rowBand K') ∘ F
    MapsTo f D (rowBand K') ∧ InjOn f D ∧
      ∀ z ∈ rowBand K, ∀ w ∈ rowBand K', F z = H w → z ∈ D ∧ f z = w := by
  intro D f
  have over {z : ℂ} (hz : z ∈ D) : f z ∈ rowBand K' ∧ H (f z) = F z :=
    invFunOn_pos (show F z ∈ H '' rowBand K' from hz.2)
  refine ⟨fun _ hz => (over hz).1, ?_, ?_⟩
  · intro z hz w hw eq
    exact l.inj hz.1 hw.1 ((over hz).2.symm.trans ((congrArg H eq).trans (over hw).2))
  intro z hz w hw eq
  refine ⟨⟨hz, w, hw, eq.symm⟩, ?_⟩
  exact (congrArg (invFunOn H (rowBand K')) eq).trans (r₀.inj.leftInvOn_invFunOn hw)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
