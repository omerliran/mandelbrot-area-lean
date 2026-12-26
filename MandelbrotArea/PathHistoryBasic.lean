module

public import MandelbrotArea.LaneHistoryMain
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
# Projected occurrences from a fixed family of physical leaves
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

/-- Project every significant physical gap on the specified leaves.
All levels use the very same finest disk frames. -/
@[expose] public def projectedGaps (d : DiskFrames (markSet m x P h) D χ)
    (F : Set (ℝ → ℂ)) (j : ℕ) : Set C(I,ℂ) :=
  {γ | ∃ p : markSet m x P j ⊆ markSet m x P h, ∃ L ∈ F,
    ∃ cL : ContinuousOn L (Icc 0 1), ∃ α β a b,
    ∃ g : DiskGap (markSet m x P j) D L α β a b, g.essential cL d p ∧
      γ = (projectPath x P)^[j] (g.path cL d p)}

public theorem DiskGap.projected (g : DiskGap (markSet m x P j) D L α β a b)
    {p : markSet m x P j ⊆ markSet m x P h}
    (v : L ∈ F) (w : g.essential cL d p) :
    (projectPath x P)^[j] (g.path cL d p) ∈ projectedGaps d F j :=
  ⟨p,L,v,cL,α,β,a,b,g,w,rfl⟩

/-- The information about the family needed in the crossing argument.
Distinctness is derived using the diagram, including for returns to
a single label in the original drawing. -/
public structure CrossingFamily (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ)
    (K : Set ℂ) (a₀ : ℝ) (X : Set C(I,ℂ)) : Prop where
  labels_mem : labels m x ⊆ K
  pole : (a₀:ℂ) ∉ K
  framed : Framed (invertAt a₀ '' labels m x) (invertAt a₀ '' K)
  diagram : Depicts (labels m x) K X
  realized : Realized m x P X
  distinct : ∀ γ ∈ X, γ 0 ≠ γ 1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
