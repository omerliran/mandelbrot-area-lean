module

public import MandelbrotArea.PaidArcBasic

/-!
# Interior arc points lie in a buffered patch after a deck change
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U T M Y : Set ℂ} {D : ℂ → Set ℂ}
  {x a₀ b₀ : ℂ} {n h : ℕ} {i : Idx} {s r t : ℝ} {t₀ : I}

public theorem HitGap.arc_patch (v₀ : HitGap E B P G J h T M D s r t a₀ b₀)
    (c : ContinuousOn (E.leaf s) (Icc 0 1))
    (l : LiftedLane E B x n U P G F J i Y) (d : Deck P Q)
    (s₀ : s ∈ bufferedBase (E.earlyBase B P G J h T)) (w₀ : t₀ ∈ Ioo 0 1) :
    ∃ b₁ : BufferedLane A B x n U P h (Q '' T),
      v₀.gap.arc c t₀ ∈ b₁.patch ∧ b₁.G = Q ∘ G := by
  have p := leafTime_in v₀.gap.lt.ne w₀
  rw [min_eq_left v₀.gap.lt.le, max_eq_right v₀.gap.lt.le] at p
  exact v₀.hit.moved_patch (r := leafTime r t t₀) l d s₀
    ⟨v₀.gap.left.time.1.trans_lt p.1, p.2⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
