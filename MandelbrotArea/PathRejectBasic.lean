module

public import MandelbrotArea.LaneWordsMain
public import MandelbrotArea.LaneWordsMatch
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
# Exceptional leaves defined by actual disjoint traversals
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
  {n₀ : ℕ}

/-- A nonperipheral capped segment on an actual leaf. -/
@[expose] public def Significant (S : Layout Idx) (Q : ℂ → ℂ)
    (L : ℝ → ℂ) (J : Set ℝ) (τ : C(I,ℂ)) :=
  CappedRun S Q L J τ ∧ J ⊆ Ioo 0 1 ∧ ¬ Peripheral (Q ⁻¹' S.marks) τ

/-- At some stage an accessible mark has an unselected departure.
We can pay for all such leaves, whether or not it is their first rejection. -/
@[expose] public def Layout.rejected (S : Layout Idx) (x : ℂ) (P : ℂ ≃ₜ ℂ)
    (j : ℕ) (α : ℕ → ℝ) (h : ℕ) (L : ℝ → ℂ) : Prop :=
  ∃ s < h, ∃ J τ, Significant S (P ∘ quad x)^[j] L J τ ∧
    S.accessible (P ∘ quad x)^[j] α s (τ 0) ∧
    ∀ l ∈ S.selected (α s), ¬ Lane.carries l ((projectPath x P)^[j] τ)

/-- Many disjoint intervals start at accessible marks. There is no
ordering or measurability assumption on the witnessing choices. -/
@[expose] public def Layout.frequent (S : Layout Idx) (Q : ℂ → ℂ)
    (α : ℕ → ℝ) (h n : ℕ) (L : ℝ → ℂ) : Prop :=
  ∃ D : Fin n → Set ℝ, Pairwise (fun i k => Disjoint (D i) (D k)) ∧
    ∀ i, ∃ τ, Significant S Q L (D i) τ ∧ S.accessible Q α h (τ 0)

public theorem Tested.single (p : Tested V L J) (s : J ⊆ Ioo 0 1) :
    TestCount V L 1 :=
  ⟨fun _ => J,fun _ => s,fun i k ne => (ne (Subsingleton.elim i k)).elim,fun _ => p⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
