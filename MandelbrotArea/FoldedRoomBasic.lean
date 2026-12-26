module

public import MandelbrotArea.RoomScaleMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compactness and a uniform gap at a folded physical end
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f g Q : ℂ → ℂ}
  {K U V W : Set ℂ} {x y z : ℂ} {p q h t r δ : ℝ} {n k j : ℤ}
  {ε α β s u v a b w : ℝ} {N : ℕ} {e : ℂ}
  {B C : ℝ} {L : ℕ} {c : Idx → ℝ}
  {D : Set ℂ}

/-- A source end with twice the period of the base strip in the
actual final layout. The end itself need only be embedded on the
lower half, modulo its period. -/
public structure FoldedEnd (S T : Layout Idx) (i : Idx)
    (f : ℂ → ℂ) (h r : ℝ) (N L : ℕ) : Prop where
  cut : RoomCut (S.width i) h r N L
  compare : ∃ c ε, ThinEnds S T c ε ∧ ε ≤ clearance N/4
  strip : StripEnd f (T.island i) (2*S.width i)
  into : MapsTo f (band 1) T.region

public theorem FoldedEnd.compact (b₀ : FoldedEnd S T i f h r N L) :
    IsCompact (closure (filledStrip f (T.island i) h)) :=
  (b₀.strip.bounded (b₀.cut.half.trans (half_lt_self one_pos))).isCompact_closure

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
