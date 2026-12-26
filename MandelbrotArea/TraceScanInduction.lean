module

public import MandelbrotArea.TraceScanLink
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
# Recording the first visit to each disk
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

/-- A revisit reuses its previous certificate. On the first visit to
a new disk, the estimate for the next pool applies. The hypothesis on
the total source set is needed even if the list has many repetitions. -/
public theorem scan_marks [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (e : S.marks = labels m x)
    (a : Antitone α) (r : ¬ S.rejected x P j α h₀ L)
    (p : C₁.card ≤ h₀)
    (k : LinkedFrom a₀ w) (g : ∀ τ ∈ w, ∃ J, Significant S (P ∘ quad x)^[j] L J τ)
    (u : sourcesOf w ⊆ C₁)
    (b : a₀ ∈ C₀) (t : C₀ ⊆ C₁) (v : S.seen (P ∘ quad x)^[j] α C₀) :
    ∀ τ ∈ w, S.accessible (P ∘ quad x)^[j] α h₀ (τ 0) ∧
      S.letter (P ∘ quad x)^[j] (α h₀) (τ 0) τ := by
  induction w generalizing a₀ C₀ with
  | nil => simp
  | cons η w ih =>
    rw [LinkedFrom,Follows] at k
    obtain ⟨rfl,tail⟩ := k
    have pos := Finset.card_pos.mpr (show C₀.Nonempty from ⟨_,b⟩)
    have le := (Finset.card_le_card t).trans p
    have lt : C₀.card - 1 < h₀ := by omega
    obtain ⟨J,x₀⟩ := g η (List.mem_cons_self ..)
    have m := v _ b
    obtain ⟨o,f⟩ := x₀.advance d c e r lt m
    intro τ j₀
    rcases List.mem_cons.mp j₀ with rfl|j₀
    · exact ⟨Layout.accessible_mono m lt.le,Layout.letter_mono (a lt.le) f⟩
    have sub : sourcesOf w ⊆ C₁ := by
      intro z hz
      exact u (by simp only [sourcesOf,List.map_cons,List.toFinset_cons]
                  exact Finset.mem_insert_of_mem hz)
    have l : η 1 ∈ C₁ := sub (LinkedFrom.first tail (List.ne_nil_of_mem j₀))
    exact ih tail (fun _ k => g _ (List.mem_cons_of_mem _ k)) sub
      (Finset.mem_insert_self (η 1) C₀) (Finset.insert_subset l t)
      (Layout.seen_insert v ⟨_,b⟩ o) τ j₀

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
