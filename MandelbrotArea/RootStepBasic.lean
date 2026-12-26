module

public import MandelbrotArea.UnvisitedMain
public import MandelbrotArea.PrimaryLiftSquare
public import MandelbrotArea.CapJoinTimes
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
# Endpoint transport by a square root on a path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M K D U V : Set ℂ} {a b x y z w v p q : ℂ}
  {f g : ℂ → ℂ} {γ η ρ ξ τ : C(I,ℂ)} {s t : I}

/-- A specified pair of endpoint values is joined by a continuous
square root along the path relative to one puncture. -/
@[expose] public def RootStep (a : ℂ) (γ : C(I,ℂ)) (x y : ℂ) : Prop :=
  ∃ ρ : C(I,ℂ), ρ 0 = x ∧ ρ 1 = y ∧ ∀ t, ρ t ^ 2 = γ t - a

public theorem RootStep.left (h : RootStep a γ x y) : x ^ 2 = γ 0 - a := by
  obtain ⟨ρ,rfl,_,c⟩ := h
  exact c 0

public theorem RootStep.right (h : RootStep a γ x y) : y ^ 2 = γ 1 - a := by
  obtain ⟨ρ,_,rfl,c⟩ := h
  exact c 1

public theorem RootStep.rev (h : RootStep a γ x y) :
    RootStep a (backPath γ) y x := by
  obtain ⟨ρ,rfl,rfl,c⟩ := h
  exact ⟨backPath ρ,backPath_zero ρ,backPath_one ρ,fun t => c (unitInterval.symm t)⟩

public theorem RootStep.neg (h : RootStep a γ x y) :
    RootStep a γ (-x) (-y) := by
  obtain ⟨ρ,rfl,rfl,c⟩ := h
  exact ⟨-ρ,rfl,rfl,fun t => by simpa using c t⟩

public theorem rootStep_on (c : ContinuousOn f K)
    (q : ∀ z ∈ K, f z ^ 2 = z - a) (m : ∀ t, γ t ∈ K) :
    RootStep a γ (f (γ 0)) (f (γ 1)) :=
  ⟨⟨_,c.comp_continuous γ.continuous m⟩,rfl,rfl,fun t => q _ (m t)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
