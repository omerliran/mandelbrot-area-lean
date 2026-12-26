module

public import MandelbrotArea.LaneTraceDiagram
public import MandelbrotArea.PairGeometryMain
public import MandelbrotArea.TraceScanCodes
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
# Actual primary pairs on the physical boxes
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

/-- The paths on which the transverse mass is measured. -/
@[expose] public def Layout.physicalLeaves (A : Layout Idx) : Set (ℝ → ℂ) :=
  {L | ∃ l : Lane A, ∃ s ∈ l.rep.middle, L = l.rep.leaf s}

/-- The complete finest code uses the actual primary labels. -/
@[expose] public def fullCode (d : DiskFrames (markSet m x P h) D χ)
    (Z : ℂ → Finset (List C(I,ℂ))) (L : ℝ → ℂ) : Prop :=
  ∃ a b, DiskHit (markSet m x P 0) D L 0 a ∧ DiskHit (markSet m x P 0) D L 1 b ∧
    ∃ ω ∈ Z a, CodeLeaf d a b ω L

/-- Every path in a particular closed box has these same endpoint labels. -/
@[expose] public def FixedPair (D : ℂ → Set ℂ) (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ)
    {B : Layout (Fin (m+1))} (E : Passage B) (v : ℂ × ℂ) : Prop :=
  v.1 ∈ labels m x ∧ v.2 ∈ labels m x ∧
    ∀ r ∈ E.baseInterval, DiskHit (markSet m x P 0) D (E.leaf r) 0 v.1 ∧
      DiskHit (markSet m x P 0) D (E.leaf r) 1 v.2

public theorem Layout.transverse_local (A : Layout Idx) [Fintype (Lane A)]
    (w : ∀ L ∈ A.physicalLeaves, P₁ L → P₂ L) :
    A.transverse P₁ ≤ A.transverse P₂ := by
  apply Finset.sum_le_sum
  intro l _
  exact measureReal_mono (fun r t => ⟨t.1,w _ ⟨l,r,t.1,rfl⟩ t.2⟩)
    (measure_ne_top_of_subset (fun _ h => h.1) measure_Ioo_lt_top.ne)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
