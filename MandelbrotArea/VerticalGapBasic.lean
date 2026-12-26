module

public import MandelbrotArea.VerticalMain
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
# The primary disks at the ends of each closed vertical
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {X Y : Side S}
  {i k : Idx} {a b z : ℂ} {s r : ℝ} {t : I} {γ η ρ ξ : C(I,ℂ)} {v : I → ℂ}
  {m n j h : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {K M N : Set ℂ} {p : M ⊆ N} {f : DiskFrames N D χ} {L : ℝ → ℂ}
  {T : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {G : ℕ → ℂ → ℂ}
  {δ : ℝ} {q : ℕ} {b₀ : Sizes}

/-- Identify the primary marks and disks of a physical layout
without imposing any agreement between the two choices of charts. -/
public structure Layout.AtDisks (S : Layout Idx) (M : Set ℂ)
    (D : ℂ → Set ℂ) : Prop where
  marks : S.marks = M
  islands : ∀ i, D (S.chart i 0) = S.island i

public theorem Layout.AtDisks.center (w : S.AtDisks M D) (i : Idx) :
    S.chart i 0 ∈ M := w.marks ▸ (show S.chart i 0 ∈ S.marks from ⟨i,rfl⟩)

public theorem Passage.rim_islands (E : Passage S) :
    ∃ i k, ∀ s ∈ E.baseInterval, E.leaf s 0 ∈ S.island i ∧ E.leaf s 1 ∈ S.island k := by
  obtain ⟨i,k,l,r⟩ := E.rim_labels
  refine ⟨i,k,fun s h => ?_⟩
  obtain ⟨w,a,c⟩ := l s h
  obtain ⟨z,b,d⟩ := r s h
  exact ⟨⟨w,mem_closedBall_zero_iff.mpr a.le,c⟩,⟨z,mem_closedBall_zero_iff.mpr b.le,d⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
