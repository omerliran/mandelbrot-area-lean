module

public import MandelbrotArea.TipCutMain
public import MandelbrotArea.AnnulusTurnUnique
public import MandelbrotArea.AnnulusTurnSquare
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
# One lift for both tips of a moving middle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i j i' j' : Idx}
  {X Y X' Y' : Side S} {r s : ℝ} {f g : ℂ → ℂ}
  {v w γ η ρ τ α β ξ : C(I,ℂ)} {F Q : I × I → ℂ}

/-- A square lift with prescribed initial path. -/
public structure TipLift (S : Layout Idx) (F : I × I → ℂ) (v : C(I,ℂ))
    (Q : I × I → ℂ) : Prop where
  cont : Continuous Q
  inside : ∀ z, Q z ∈ disk
  over : ∀ z, S.proj (Q z) = F z
  start : ∀ t, Q (0,t) = v t

/-- One deck transformation must match both sides of the ordered pair. -/
@[expose] public def SameEnds (X Y X' Y' : Side S) : Prop :=
  ∃ g : ℂ → ℂ, ∃ d : ClosedDeck S.proj g, X'.move d = X ∧ Y'.move d = Y

public theorem SameEnds.related {R T : Passage S}
    (h : SameEnds R.start R.finish T.start T.finish) : R.related T := by
  obtain ⟨g,d,x,y⟩ := h
  exact Passage.related.symm (show T.related R from
    ⟨g,d,congrArg Side.arc x,congrArg Side.arc y⟩)

public theorem SameEnds.eq (h : SameEnds X Y X' Y') : X = Y ↔ X' = Y' := by
  obtain ⟨g,d,rfl,rfl⟩ := h
  refine ⟨fun t => ?_,fun t => by rw [t]⟩
  obtain ⟨f,u,e⟩ := d.inverse
  rw [← X'.back d u e.1,← Y'.back d u e.1,t]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
