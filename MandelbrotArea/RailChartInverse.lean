module

public import MandelbrotArea.RailChartBasic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Analytic inversion and openness for a rail chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {K : Set ℝ} {F : ℂ → ℂ}

public theorem RailChart.inverse (q : RailChart K F) :
    AnalyticOnNhd ℂ (invFunOn F (rowBand K)) (F '' rowBand K) := by
  rintro _ ⟨z,hz,rfl⟩
  exact inverse_analytic (rowBand_open q.good) q.inj hz (q.reg z hz)

public theorem RailChart.open_image (q : RailChart K F) : IsOpen (F '' rowBand K) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  have op := rowBand_open q.good
  have nz := q.inj.deriv_ne_zero op hz (q.reg z hz)
  rw [← (q.reg z hz).hasStrictDerivAt.map_nhds_eq nz]
  exact Filter.image_mem_map (op.mem_nhds hz)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
