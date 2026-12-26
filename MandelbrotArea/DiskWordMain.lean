module

public import MandelbrotArea.DiskWordExists
public import MandelbrotArea.DiskWordAll
public import MandelbrotArea.DiskWordLinked
public import MandelbrotArea.DiskWordVisit
public import MandelbrotArea.DiskWordTimes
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
# From a continuous leaf to an ordered finite list of tested gaps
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

/-- All steps of this physical word are tested on their original
open intervals. These intervals are pairwise disjoint. -/
public theorem PhysicalWord.traversals
    {f : DiskFrames (markSet m x P h) D χ} {p : markSet m x P j ⊆ markSet m x P h}
    (v : PhysicalWord f p cL α a β b ω)
    (l : Layered m x P ψ φ s G k h D) (t : Cycles m x P)
    (u : j ≤ h) (stage : AtStage B x ψ φ s G k (h-j)) (w : B.marks = labels m x) :
    Traversals B (P ∘ quad x)^[j] L ω := by
  obtain ⟨r,o,m⟩ := v.times
  refine ⟨fun i => Ioo (r i).1 (r i).2,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro s a b
    rcases lt_or_gt_of_ne ne with q | q
    · exact (a.2.trans_le (m i j q)).not_ge b.1.le
    exact (b.2.trans_le (m j i q)).not_ge a.1.le
  intro i
  obtain ⟨_,_,y,z,g,e,rw₁⟩ := o i
  rw [rw₁]
  exact g.significant cL l t f u stage w e

/-- Starting with just the contacts at the two ends produces the
finite linked traversal list for the stopped-code estimate. -/
public theorem Layered.record
    (l : Layered m x P ψ φ s G k h D) (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (f : DiskFrames (markSet m x P h) D χ)
    (u : j ≤ h) (stage : AtStage B x ψ φ s G k (h-j)) (w : B.marks = labels m x)
    (cL : ContinuousOn L (Icc 0 1)) (v : DiskHit (markSet m x P j) D L 0 a)
    (r : DiskHit (markSet m x P j) D L 1 b) :
    ∃ ω, PhysicalWord f (markSet_mono d.cycle u) cL 0 a 1 b ω ∧
      LinkedFrom a ω ∧ Traversals B (P ∘ quad x)^[j] L ω ∧
      ∀ y, (∃ t, DiskHit (markSet m x P j) D L t y) ↔ y ∈ sourcesOf ω ∨ y = b := by
  have k : (markSet m x P j).Finite := (d.cycle.count d.pos j).1
  obtain ⟨ω,h⟩ := record_word f (markSet_mono d.cycle u) k cL v r zero_le_one
  refine ⟨ω,h,h.linked,h.traversals l d.cycle u stage w,?_⟩
  intro y
  rw [← h.visits k]
  exact ⟨fun ⟨t,z⟩ => ⟨t,z.time,z⟩,fun ⟨t,_,z⟩ => ⟨t,z⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
