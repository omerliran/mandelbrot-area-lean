module

public import MandelbrotArea.LiftRetractionBasic

/-!
# The enlarged chart contains the old disk and has a continuous inverse
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {C : ℂ → ℂ} {B V : Set ℂ} {R r : ℝ}

public theorem Grown.image_open (g : Grown C B V R r) :
    IsOpen (C '' ball (0:ℂ) r) :=
  chart_open isOpen_ball g.analytic g.inj

public theorem Grown.inv_cont (g : Grown C B V R r) :
    ContinuousOn (invFunOn C (ball (0:ℂ) r)) (C '' ball (0:ℂ) r) :=
  (chart_inverse isOpen_ball g.analytic g.inj).continuousOn

public theorem Grown.contains (g : Grown C B V R r) :
    B ⊆ C '' ball (0:ℂ) r := by
  rw [← g.chart.image]
  exact image_mono (closedBall_subset_ball g.large)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
