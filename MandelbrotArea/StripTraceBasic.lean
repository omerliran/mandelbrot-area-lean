module

public import MandelbrotArea.UnitCrossMain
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
# Physical time and squared length density along a strip crossing
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H Q : ℂ → ℂ} {v : I → ℂ} {η : C(I,ℂ)} {F Z : ℝ → ℂ} {V : ℂ → ℝ}
  {A : Set ℂ} {J : Set ℝ} {a b s t k d : ℝ} {t₀ t₁ : I} {z : ℂ}

/-- Physical time corresponding to a unit-interval parameter.
The endpoints may be given in either order. -/
@[expose] public def leafTime (a b : ℝ) (t : I) := a + (b-a)*t.val

/-- Parameter of an interior time. The values outside the segment
will not be used. -/
@[expose] public def stripTime (a b t : ℝ) : I :=
  Set.projIcc (0:ℝ) 1 zero_le_one ((t-a)/(b-a))

/-- A continuous strip coordinate on the actual open physical segment.
The compact intervals may depend on d. -/
public structure StripTrace (H : ℂ → ℂ) (A : Set ℂ) (F Z : ℝ → ℂ) (J : Set ℝ) : Prop where
  cont : ContinuousOn Z J
  along : ∀ t ∈ J, F t = H (Z t)
  cross : ∀ d : ℝ, 0 < d → d < 1 →
    ∃ s t : ℝ, s < t ∧ Icc s t ⊆ J ∧ dist (Z s) (Z t) = d ∧ MapsTo Z (Icc s t) A

/-- On this open test set the physical squared density dominates
the squared inverse speed of H. -/
public structure StripTest (H : ℂ → ℂ) (A : Set ℂ) (V : ℂ → ℝ) : Prop where
  regular : AnalyticOnNhd ℂ H A
  major : ∀ z ∈ A, 1 ≤ V (H z) * ‖deriv H z‖ ^ 2

public theorem StripTest.ne (h : StripTest H A V) (a : z ∈ A) : deriv H z ≠ 0 := by
  intro e
  have s := h.major z a
  rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at s
  exact one_pos.not_ge s

/-- Squared length density along a physical leaf with real time. -/
@[expose] public def leafEnergy (V : ℂ → ℝ) (F : ℝ → ℂ) (t : ℝ) :=
  V (F t) * ‖deriv F t‖ ^ 2

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
