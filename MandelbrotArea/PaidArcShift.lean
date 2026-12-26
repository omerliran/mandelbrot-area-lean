module

public import MandelbrotArea.PaidArcBasic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Translating a physical inverse by an integral number of strip periods
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {i : Idx} {x : ℂ} {n : ℕ} {F : ℂ → ℂ}

public theorem OverStrip.shift (l : OverStrip B i x n F) (k : ℤ) :
    OverStrip B i x n (shiftedInverse F k (B.width i)) := by
  let a := ((-k : ℤ) : ℂ) * (B.width i : ℂ)
  have into (z : ℂ) (hz : z ∈ band 1) : z + a ∈ band 1 :=
    band_translate hz (-k) (B.width i)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z hz
    have reg : AnalyticAt ℂ (fun w : ℂ ↦ w + a) z := analyticAt_id.add analyticAt_const
    exact (l.map.reg _ (into z hz)).comp_of_eq reg rfl
  · intro z hz
    have der := HasDerivAt.comp_add_const z a (l.map.reg _ (into z hz)).differentiableAt.hasDerivAt
    exact der.deriv.trans_ne (l.map.ne _ (into z hz))
  · intro z hz
    exact (l.over _ (into z hz)).trans ((B.turn i).project_int B.cover hz (-k))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
