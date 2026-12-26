module

public import MandelbrotArea.LaneWordsChoices
public import MandelbrotArea.LaneWordsCodes
public import MandelbrotArea.LaneWordsStep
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
# Exponential word count independent of period for bounded steps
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

/-- Every word of at most b selected actual classes can be recorded
by one of at most (1+q·2^N)^b lists per initial mark. -/
public theorem Layout.word_choices [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (b : j ≤ N*(m+1)) (a : 0 < θ) (w₀ : ∀ i, S.width i ≤ q * θ)
    (a₀ : ℂ) (b₀ : ℕ) :
    ∃ Z : Finset (List C(I,ℂ)), Z.card ≤ (1+q*2^N)^b₀ ∧
      ∀ w, Follows (S.letter (P ∘ quad x)^[j] θ) a₀ w → w.length ≤ b₀ →
        ∃ y ∈ Z, MatchWord ((P ∘ quad x)^[j] ⁻¹' S.marks) w y :=
  word_codes (Layout.letter_choices d c pos e b a w₀) b₀ a₀

public theorem Follows.mono {p' : ℂ → C(I,ℂ) → Prop} (u : ∀ a τ, p a τ → p' a τ)
    (h : Follows p a₀ w) : Follows p' a₀ w := by
  induction w generalizing a₀ with
  | nil => simp [Follows]
  | cons τ w ih =>
    rw [Follows] at h ⊢
    exact ⟨u _ _ h.1,ih h.2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
