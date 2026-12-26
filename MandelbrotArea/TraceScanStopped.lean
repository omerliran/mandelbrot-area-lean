module

public import MandelbrotArea.TraceScanMain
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
# Stopping before a departure from the last new disk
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

/-- A prefix through exactly the first new terminal mark after
h distinct departing marks. The last mark is not charged as a source. -/
@[expose] public def FirstStop (h : ℕ) (w w' : List C(I,ℂ)) : Prop :=
  List.IsPrefix w' w ∧ (sourcesOf w').card = h ∧
    ∃ u τ, w' = u ++ [τ] ∧ τ 1 ∉ sourcesOf w'

/-- Stop on reaching h new marks or keep the whole word. Both
alternatives use only the original disjoint time intervals. -/
public theorem Traversals.stopped [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (e : S.marks = labels m x)
    (a : Antitone α) (r : ¬ S.rejected x P j α h₀ L)
    (f₀ : ¬ S.frequent (P ∘ quad x)^[j] α h₀ n₀ L) (p : 0 < n₀)
    (s : S.accessible (P ∘ quad x)^[j] α 0 a₀)
    (k : LinkedFrom a₀ w) (g : Traversals S (P ∘ quad x)^[j] L w)
    (t : 0 < h₀) :
    ∃ w', (w' = w ∨ FirstStop h₀ w w') ∧
      LinkedFrom a₀ w' ∧ Traversals S (P ∘ quad x)^[j] L w' ∧
      w'.length < n₀ ∧ Follows (S.letter (P ∘ quad x)^[j] (α h₀)) a₀ w' := by
  rcases le_or_gt (sourcesOf w).card h₀ with b|b
  · exact ⟨w,Or.inl rfl,k,g,Traversals.scanned d c e a r f₀ p s k g b⟩
  obtain ⟨u,τ,i,b₀,z⟩ := stop_prefix t b k
  let y := u ++ [τ]
  have eq : w.take y.length = y := by
    obtain ⟨t',r'⟩ := i
    rw [← r']
    exact List.take_left
  have l : LinkedFrom a₀ y := eq ▸ k.take y.length
  have m : Traversals S (P ∘ quad x)^[j] L y := eq ▸ g.take y.length
  exact ⟨y,Or.inr ⟨i,b₀,u,τ,rfl,z⟩,l,m,Traversals.scanned d c e a r f₀ p s l m b₀.le⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
