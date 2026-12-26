module

public import MandelbrotArea.PathScaleMain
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
# Scanning an actual word by first visits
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
  {d h i₀ : ℕ} {y : ℝ}
  {C₀ C₁ : Finset ℂ} {ρ : C(I,ℂ)}

/-- Ordered paths with matching endpoints and a specified first mark. -/
@[expose] public def LinkedFrom (a₀ : ℂ) (w : List C(I,ℂ)) :=
  Follows (fun a τ => τ 0 = a) a₀ w

/-- Only departing marks are included. A new disk reached at the stop
does not create an extra departure. -/
@[expose] public def sourcesOf (w : List C(I,ℂ)) :=
  (w.map (fun τ => τ 0)).toFinset

/-- The intervals are disjoint as subsets of open real time. -/
@[expose] public def Traversals (S : Layout Idx) (Q : ℂ → ℂ)
    (L : ℝ → ℂ) (w : List C(I,ℂ)) : Prop :=
  ∃ D : Fin w.length → Set ℝ, Pairwise (fun i k => Disjoint (D i) (D k)) ∧
    ∀ i, Significant S Q L (D i) (w.get i)

/-- All visited marks are accessible at the number of discoveries so far. -/
@[expose] public def Layout.seen (S : Layout Idx) (Q : ℂ → ℂ)
    (α : ℕ → ℝ) (C₀ : Finset ℂ) : Prop :=
  ∀ a ∈ C₀, S.accessible Q α (C₀.card - 1) a

/-- Besides the initial mark, an arrival advances the count just
when it is new. -/
public theorem Layout.seen_insert (v : S.seen Q α C₀) (m : C₀.Nonempty)
    (b : S.accessible Q α (C₀.card - 1 + 1) a₀) : S.seen Q α (insert a₀ C₀) := by
  by_cases e : a₀ ∈ C₀
  · rwa [Finset.insert_eq_of_mem e]
  have p := Finset.card_pos.mpr m
  intro a k
  rw [Finset.card_insert_of_notMem e]
  rcases Finset.mem_insert.mp k with rfl|r
  · exact Layout.accessible_mono b (by omega)
  exact Layout.accessible_mono (v a r) (by omega)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
