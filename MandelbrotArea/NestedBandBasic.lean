module

public import MandelbrotArea.NestedLiftMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Physical nesting and the matched analytic strip lift
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {X Y : Side S}
  {a b c p q ε δ : ℝ} {α : Idx → ℝ} {f g F : ℂ → ℂ} {x y z : ℂ} {n : ℤ}

/-- Thin neighborhoods of the smaller disks cover the original ones. -/
public structure ThinEnds (B D : Layout Idx) (α : Idx → ℝ) (ε : ℝ) : Prop
    extends NestedEnds B D where
  small : ε < 1/4
  pos : ∀ i, 0 < α i
  le : ∀ i, α i ≤ ε
  fit : ∀ i, B.island i ⊆ D.pool i (α i)

/-- A single chosen strip lift taking the lower end to the prescribed band. -/
public structure LowMatch (B D : Layout Idx) (i : Idx) (a : ℝ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (band 1)
  into : MapsTo f (band 1) (band 1)
  over : ∀ z ∈ band 1, D.strip i (f z) = B.strip i z
  low : ∃ δ > 0, MapsTo f (band δ) (band a)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
