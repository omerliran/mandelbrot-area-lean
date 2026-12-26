module

public import MandelbrotArea.LaneReachMain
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
# Words of consecutive marked traversals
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
  {f g : ↥disk → ℂ} {b₁ : ℂ}
  {D₀ : Idx → Set ℂ} {α : ℕ → ℝ} {u₀ : ℕ → ℕ} {h₀ d₀ : ℕ}
  {U : Set ℂ} {p : ℂ → C(I,ℂ) → Prop} {w w' : List C(I,ℂ)}

/-- The allowed letters at one inverse starting point. -/
@[expose] public def Layout.letter (S : Layout Idx) (Q : ℂ → ℂ) (θ : ℝ)
    (a₀ : ℂ) (τ : C(I,ℂ)) : Prop :=
  ∃ l ∈ S.selected θ, τ ∈ Lane.records l Q a₀

/-- After a letter the allowed choices depend on its terminal mark. -/
@[expose] public def Follows (p : ℂ → C(I,ℂ) → Prop) : ℂ → List C(I,ℂ) → Prop
  | _, [] => True
  | a, τ :: w => p a τ ∧ Follows p (τ 1) w

/-- Match the physical marked classes in the given order. -/
@[expose] public def MatchWord (U : Set ℂ) (w w' : List C(I,ℂ)) :=
  List.Forall₂ (Same U) w w'

public theorem Layout.letter_mono (u : s ≤ θ) (h : S.letter Q θ a₀ τ) :
    S.letter Q s a₀ τ := by
  obtain ⟨l,b,c⟩ := h
  exact ⟨l,S.selected_mono u b,c⟩

public theorem Layout.letter_start (p : S.letter Q θ a₀ τ) : τ 0 = a₀ := by
  obtain ⟨_,_,b,_⟩ := p
  exact b

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
