module

public import MandelbrotArea.OmitRunMain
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
# Selecting directed lanes by their buffered width
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H : ℂ → ℂ} {V W : ℂ → ℝ} {L : ℝ → ℂ}
  {A D : Set ℂ} {J K : Set ℝ} {a b s t k r : ℝ} {n : ℕ} {z : ℂ}
  {i : Idx} {R : Set (Lane S × Bool)} {F : Λ → ℂ → ℂ} {Q : ℂ → ℂ} {a₀ : ℂ}
  {Y : Side S} {E' : Passage S} {τ ξ η : C(I,ℂ)} {m j u k₀ N : ℕ}
  {x : ℂ} {P : ℂ ≃ₜ ℂ} {B : Layout (Fin (m+1))}
  {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ : ℝ}
  {l k' : Lane S × Bool} {θ ω : ℝ} {q : ℕ}

/-- Select by the width remaining after taking one unit off each end. -/
@[expose] public def Layout.selected (S : Layout Idx) (θ : ℝ) :=
  {l : Lane S × Bool | θ ≤ l.1.rep.span - 2}

@[expose] public def Lane.opposite (l : Lane S × Bool) := (l.1,!l.2)

@[expose] public def Lane.source (l : Lane S × Bool) := (station l).label

@[expose] public def Lane.target (l : Lane S × Bool) := source (opposite l)

@[expose] public def Lane.carries (l : Lane S × Bool) (τ : C(I,ℂ)) :=
  ByEnds (station l).route.start (station l).route.finish τ

@[expose] public def Layout.outgoing (S : Layout Idx) (i : Idx) (θ : ℝ) :=
  {l ∈ S.selected θ | Lane.source l = i}

@[expose] public def Layout.incoming (S : Layout Idx) (i : Idx) (θ : ℝ) :=
  {l ∈ S.selected θ | Lane.target l = i}

public theorem Lane.twice (l : Lane S × Bool) : opposite (opposite l) = l := by
  simp [opposite]

public theorem Lane.opposite_inj (S : Layout Idx) :
    Injective (opposite (S := S)) := LeftInverse.injective twice

public theorem Layout.selected_mono (S : Layout Idx) :
    Antitone S.selected := fun _ _ h _ k => h.trans k

public theorem Lane.opposite_selected :
    opposite l ∈ S.selected θ ↔ l ∈ S.selected θ := Iff.rfl

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
