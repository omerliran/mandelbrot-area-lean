module

public import MandelbrotArea.ClosedChartMain
public import MandelbrotArea.DiskSystemBlock
public import MandelbrotArea.DiskSystemCompact
public import MandelbrotArea.PrimaryMotionGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind
public import Ray.Analytic.Log
public import Ray.Analytic.Analytic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MandelbrotArea.SquaringChart
public import MandelbrotArea.DiskLift

/-!
# Closed analytic return layers and coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open MandelbrotArea.Periods.Parapuzzle MandelbrotArea.Periods.Renorm.Coverage.Surface Polynomial
open scoped ComplexConjugate unitInterval
variable {m n k j i : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- Along the marked itinerary all closed return layers have charts
that remain analytic and one-to-one past the circle. -/
public theorem Weak.layer_closed (h : Weak b m n x ψ φ) (w : Slice b s) (p : j ≤ n) :
    ∃ C, ClosedChart C (layer m x ψ φ s j) := by
  induction j with
  | zero =>
    exact ⟨_, Surface.DiskMap.closed_scale h.base.target (pow_pos w.pos 2) w.small⟩
  | succ j ih =>
    obtain ⟨χ, a⟩ := ih (Nat.le_of_succ_le p)
    have val : normalized m x 0 ∈ interior (layer m x ψ φ s j) := by
      have e := h.layer_mark (i := 1) (j := j) w (by omega)
      simpa only [mark_next h.base.ne, mark_zero, eval_zero] using e
    obtain ⟨g, hg, _⟩ := a.pull h.normal_degree (h.layer_target w j) val
    exact ⟨g, hg⟩

/-- Passing through the target coordinate preserves analytic continuation
to a neighborhood of the closed parameter disk. -/
public theorem Weak.coords_closed (h : Weak b m n x ψ φ) (w : Slice b s) (p : j ≤ n) :
    ∃ C, ClosedChart C (coords m x ψ φ s j) := by
  obtain ⟨g,d⟩ := h.layer_closed w p
  obtain ⟨C,t,_⟩ := d.factor h.base.target (h.layer_target w j)
  exact ⟨C,t⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
