module

public import MandelbrotArea.VisitWidthUniform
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
# Testing the integer increment of a lift of a physical end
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

/-- Lift of a physical strip end through the ordinary strip of the
same island. At first the positive integer increment is unknown. -/
public structure EndMap (S : Layout Idx) (i : Idx) (f g : ℂ → ℂ) (p : ℝ) (n : ℤ) : Prop where
  source : StripEnd f (S.island i) p
  pos : 0 < n
  shift : StripShift g 1 p (n*S.width i)
  into : MapsTo g (band 1) (band 1)
  over : ∀ z ∈ band 1, S.strip i (g z) = f z
  low : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, MapsTo g (band δ) (band ε)

/-- Translates are indexed by the target period. -/
@[expose] public def slide (U : Set ℂ) (q : ℝ) (k : ℤ) : Set ℂ :=
  {z | z + (k:ℂ)*(q:ℂ) ∈ U}

public theorem slide_open (o : IsOpen U) (q : ℝ) (k : ℤ) : IsOpen (slide U q k) :=
  o.preimage (continuous_id.add continuous_const)

public theorem EndMap.small (d : EndMap S i f g p n) :
    ∃ r, 0 < r ∧ r < 1/2 ∧ MapsTo g (band r) (band (1/2)) := by
  obtain ⟨δ,a,b⟩ := d.low (1/2) (by norm_num)
  exact ⟨min δ (1/4),lt_min a (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),b.mono_left (band_thin (min_le_left _ _))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
