module

public import MandelbrotArea.TraceScanInduction
public import MandelbrotArea.TraceScanPrefix
public import MandelbrotArea.TraceScanStop
public import MandelbrotArea.TraceScanVisit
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
# Bounding successive traversals by distinct starting marks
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

/-- Outside the two charged families, a consecutive list with at most
h distinct starting marks is short and follows the final prescription. -/
public theorem Traversals.scanned [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (e : S.marks = labels m x)
    (a : Antitone α) (r : ¬ S.rejected x P j α h₀ L)
    (f₀ : ¬ S.frequent (P ∘ quad x)^[j] α h₀ n₀ L) (p : 0 < n₀)
    (s : S.accessible (P ∘ quad x)^[j] α 0 a₀)
    (k : LinkedFrom a₀ w) (g : Traversals S (P ∘ quad x)^[j] L w)
    (b : (sourcesOf w).card ≤ h₀) :
    w.length < n₀ ∧ Follows (S.letter (P ∘ quad x)^[j] (α h₀)) a₀ w := by
  by_cases l : w = []
  · subst w
    exact ⟨p,by simp [Follows]⟩
  have initial : S.seen (P ∘ quad x)^[j] α {a₀} := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    simpa only [hz,Finset.card_singleton,Nat.sub_self] using s
  have sub : ({a₀} : Finset ℂ) ⊆ sourcesOf w := Finset.singleton_subset_iff.mpr (k.first l)
  have u := scan_marks d c e a r b k (fun _ z => g.member z) (Finset.Subset.refl _)
    (Finset.mem_singleton_self a₀) sub initial
  exact ⟨lt_of_not_ge (fun h => f₀ (g.frequent h (fun _ z => (u _ z).1))),
    k.build fun _ z => (u _ z).2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
