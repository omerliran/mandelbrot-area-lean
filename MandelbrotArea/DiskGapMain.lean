module

public import MandelbrotArea.DiskGapApart
public import MandelbrotArea.DiskGapRim
public import MandelbrotArea.DiskGapChange
public import MandelbrotArea.DiskGapContact
public import MandelbrotArea.DiskGapRun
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
# Actual gaps give the traversals used in the path tests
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

public theorem DiskLayer.mono (d : DiskLayer M D) (p : K ⊆ M) : DiskLayer K D :=
  ⟨fun a v => d.pointed a (p v),fun a v b w => d.apart a (p v) b (p w)⟩

/-- The middle avoids every retained mark even at its two tips. -/
public theorem DiskGap.middle (g : DiskGap M D L α β a b) (d : DiskLayer M D)
    (c : ContinuousOn L (Icc 0 1)) : CapMiddle M (D a) (D b) (g.arc c) := by
  refine ⟨by rw [g.arc_zero]; exact g.left.point,by rw [g.arc_one]; exact g.right.point,?_⟩
  intro t
  rcases eq_or_lt_of_le (show 0 ≤ t from t.property.1) with v | v
  · rw [← v,g.arc_zero]
    exact d.rim_unmarked g.left.mark (g.ends d c).1
  rcases eq_or_lt_of_le (show t ≤ 1 from t.property.2) with w | w
  · rw [w,g.arc_one]
    exact d.rim_unmarked g.right.mark (g.ends d c).2
  exact fun e => g.away c ⟨v,w⟩ e (interior_subset (d.pointed _ e).interior)

public theorem DiskGap.join (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N) :
    CapJoin M (D a) (D b) a b (f.cap a (g.arc c 0)) (g.arc c) (f.cap b (g.arc c 1)) :=
  f.join p g.left.mark g.right.mark (g.middle (f.layer.mono p) c)

/-- A concrete path, with both radii fixed by the terminal layer. -/
@[expose] public def DiskGap.path (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N) : C(I,ℂ) :=
  (g.join c f p).path

public theorem DiskGap.horizontal (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N) :
    Horizontal M (g.path c f p) :=
  (g.join c f p).horizontal g.left.mark g.right.mark

/-- The exact arc on an actual gap and its fixed caps realize a
traversal in the layout used for the area tests. -/
public theorem DiskGap.run (g : DiskGap (markSet m x P j) D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (l : Layered m x P ψ φ s G k h D)
    (t : Cycles m x P) (f : DiskFrames (markSet m x P h) D χ)
    (p : j ≤ h) (v : AtStage B x ψ φ s G k (h-j)) (w : B.marks = labels m x) :
    CappedRun B (P ∘ quad x)^[j] L (Ioo α β) (g.path c f (markSet_mono t p)) := by
  have e : (P ∘ quad x)^[j] a ∈ B.marks := by rw [w]; exact g.left.mark
  have q : (P ∘ quad x)^[j] b ∈ B.marks := by rw [w]; exact g.right.mark
  obtain ⟨i₁,r₁,h₁⟩ := g.left.mark
  obtain ⟨i₂,r₂,h₂⟩ := g.right.mark
  have d := l.join t f p v w (i₁ := ⟨i₁,Nat.lt_succ_of_le r₁⟩)
    (i₂ := ⟨i₂,Nat.lt_succ_of_le r₂⟩) h₁.symm h₂.symm (g.middle (l.restrict t p) c)
  rw [DiskGap.path,(g.join c f (markSet_mono t p)).same_path d]
  exact g.capped c d (g.exterior c l p (.inr rfl) v) e q

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
