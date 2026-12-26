module

public import MandelbrotArea.TraceScanStopped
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
# A uniform count for all stopped physical words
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

/-- A uniform count per starting mark for all stopped words outside
the two exceptional families. -/
@[expose] public def codeLimit (d h : ℕ) :=
  (1 + choiceQuota d h h * d) ^ visitLimit d h

public theorem Layout.stopped_codes [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (v : ∀ i, S.width i ≤ ω) (o : 0 < ω) (t : 0 < h₀)
    (y₀ : a₀ ∈ labels m x) (N : ℕ) :
    ∃ Z : Finset (List C(I,ℂ)), Z.card ≤ codeLimit (2^N) h₀ ∧
      ∀ L w, LinkedFrom a₀ w → Traversals S (P ∘ quad x)^[N*(m+1)] L w →
        ¬ S.rejected x P (N*(m+1)) (widthCut (2^N) h₀ ω) h₀ L →
        ¬ S.frequent (P ∘ quad x)^[N*(m+1)] (widthCut (2^N) h₀ ω) h₀
          (visitLimit (2^N) h₀) L →
        ∃ w', (w' = w ∨ FirstStop h₀ w w') ∧
          LinkedFrom a₀ w' ∧ Traversals S (P ∘ quad x)^[N*(m+1)] L w' ∧
          w'.length < visitLimit (2^N) h₀ ∧
          ∃ z ∈ Z, MatchWord ((P ∘ quad x)^[N*(m+1)] ⁻¹' S.marks) w' z := by
  have g : 0 < (2:ℕ)^N := by positivity
  obtain ⟨Z,b,k⟩ := S.word_choices (N := N) (q := choiceQuota (2^N) h₀ h₀)
    d c pos e le_rfl (cutoff_pos g t o h₀)
    (fun i => (v i).trans_eq (quota_width g t ω h₀).symm) a₀ (visitLimit (2^N) h₀)
  refine ⟨Z,b,fun L w l f r x₀ => ?_⟩
  obtain ⟨w',m',l',f',s',z'⟩ := Traversals.stopped d c e (cutoff_antitone g t o)
    r x₀ (limit_pos g h₀) (Layout.accessible_zero c e y₀ N _) l f t
  exact ⟨w',m',l',f',s',k w' z' s'.le⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
