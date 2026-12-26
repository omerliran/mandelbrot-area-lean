module

public import MandelbrotArea.PairMassMain
public import MandelbrotArea.ReturnWidthStage
public import MandelbrotArea.FiniteExteriorSigns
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
# Primary gaps and the retained complete leaves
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

/-- The initial path between the primary disks is an essential gap.
Its endpoints are to be read from the actual leaf. -/
@[expose] public def PrimaryLeaf (d : DiskFrames (markSet m x P h) D χ)
    (L : ℝ → ℂ) : Prop :=
  ∃ p : markSet m x P 0 ⊆ markSet m x P h,
  ∃ cL : ContinuousOn L (Icc 0 1), ∃ a b,
  ∃ g : DiskGap (markSet m x P 0) D L 0 1 a b, g.essential cL d p

/-- Keep exactly the leaves of F that have some complete word
outside the codes with a shared test of cost eight. -/
@[expose] public def retainedLeaves (d : DiskFrames (markSet m x P h) D χ)
    (F : Set (ℝ → ℂ)) : Set (ℝ → ℂ) :=
  {L ∈ F | ∃ a b ω, ¬ CheapCode d a ω ∧ CodeLeaf d a b ω L}

public theorem AtStage.disjoint_islands (t : AtStage S x ψ φ s G k u₀)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P) :
    Pairwise (fun i j => Disjoint (S.island i) (S.island j)) := by
  intro i j ne
  rw [t.2 i,t.2 j]
  exact z.hole_disjoint (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    (Fin.val_ne_of_ne ne) _ _

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
