module

public import MandelbrotArea.BoxCodeMain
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
# Scanned full words and prefixes at the last stage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}
  {ρ η γ ξ : C(I,ℂ)} {V : Set ℂ} {t : I} {χ : ℂ → ℂ → ℂ}
  {A : ℂ → ℂ → C(I,ℂ)}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {N : Set ℂ}
  {ε ζ : ℝ}
  {u₁ u₂ : ℝ × ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}
  {ω ω' : List C(I,ℂ)}
  {τ : ℝ} {e : K ⊆ M}
  {W : Set ℂ} {s₁ s₂ : ℝ}
  {L' : ℝ → ℂ} {cL' : ContinuousOn L' (Icc 0 1)}
  {α' β' : ℝ} {a' b' : ℂ} {X : Set C(I,ℂ)}
  {F : Set (ℝ → ℂ)} {a₀ : ℝ}
  {d : DiskFrames (markSet m x P h) D χ} {H : Set (Lane B)}
  {S : Layout (Fin (m+1))} {u₀ : ℕ} {α₀ : Fin (m+1) → ℝ}
  {J₀ : Set ℝ} {θ : ℝ}
  {ι : Type} {V₀ W₀ : ℂ → ℝ} {c₀ : ℕ} {U₀ : Set ℂ}
  {T₀ : ℂ → ℂ} {a₁ : ℂ} {l₀ : Lane S × Bool}
  {x₁ x₂ : ℂ} {p₀ : markSet m x P j ⊆ markSet m x P h}
  {Z : Finset (List C(I,ℂ))} {V₁ : Finset ℂ} {F' : Set (ℝ → ℂ)}
  {Idx : Type} {T₁ : Layout Idx}
  {P₁ P₂ : (ℝ → ℂ) → Prop} {U₁ : Finset ℂ}
  {Z₁ : ℂ → Finset (List C(I,ℂ))} {R₁ : Finset (ℂ × ℂ)}
  {δ₀ : ℝ} {F₀ : Set (ℝ → ℂ)}
  {h₀ : ℕ} {s₀ : ℝ}
  {b₁ : ℕ}

/-- A prefix ending at the first discovery of the specified number
of new disks. Its length and the number of codes are controlled separately. -/
@[expose] public def earlyCode (d : DiskFrames (markSet m x P h) D χ)
    (h₀ b₁ : ℕ) (Z : ℂ → Finset (List C(I,ℂ))) (L : ℝ → ℂ) : Prop :=
  ∃ a b, DiskHit (markSet m x P 0) D L 0 a ∧ DiskHit (markSet m x P 0) D L 1 b ∧
    ∃ cL : ContinuousOn L (Icc 0 1), ∃ w w',
      PhysicalWord d (Subset.refl _) cL 0 a 1 b w ∧
      FirstStop h₀ w w' ∧ w'.length < b₁ ∧
      ∃ ω ∈ Z a, MatchWord (markSet m x P h) w' ω

/-- Total exceptional family for the scan on the base layout. -/
@[expose] public def Layout.scanLoss (B : Layout Idx) (x : ℂ) (P : ℂ ≃ₜ ℂ)
    (m h₀ : ℕ) (θ : ℝ) (L : ℝ → ℂ) : Prop :=
  B.rejected x P (8*(m+1)) (widthCut (2^8) h₀ θ) h₀ L ∨
    B.frequent (P ∘ quad x)^[8*(m+1)] (widthCut (2^8) h₀ θ) h₀
      (visitLimit (2^8) h₀) L

/-- Outside the exceptional family one list per starting label
covers both full words and prefixes. -/
@[expose] public def Layout.codePool (B : Layout Idx) (x : ℂ) (P : ℂ ≃ₜ ℂ)
    (m h₀ : ℕ) (θ : ℝ) (Z : ℂ → Finset (List C(I,ℂ))) : Prop :=
  ∀ a ∈ labels m x, (Z a).card ≤ codeLimit (2^8) h₀ ∧
    ∀ L w, LinkedFrom a w → Traversals B (P ∘ quad x)^[8*(m+1)] L w →
      ¬ B.scanLoss x P m h₀ θ L →
      ∃ w', (w' = w ∨ FirstStop h₀ w w') ∧ w'.length < visitLimit (2^8) h₀ ∧
        ∃ z ∈ Z a, MatchWord (markSet m x P (8*(m+1))) w' z

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
