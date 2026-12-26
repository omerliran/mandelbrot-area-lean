module

public import MandelbrotArea.HitGapBasic

/-!
# Disjoint open gaps for arrivals at distinct lifted components
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P G : ℂ → ℂ} {U T W M : Set ℂ} {D : ℂ → Set ℂ}
  {s r t u v : ℝ} {h : ℕ} {a₀ a₁ b₀ b₁ : ℂ}

public theorem HitGap.sub (g : HitGap E B P G J h T M D s r t a₀ b₀) :
    Ioo r t ⊆ Ioo (0:ℝ) 1 :=
  Ioo_subset_Ioo g.gap.left.time.1 g.gap.right.time.2

public theorem HitGap.disjoint (g : HitGap E B P G J h T M D s r t a₀ b₀)
    (k : HitGap E B P G J h W M D s u v a₁ b₁)
    (q₀ : PuncturedLayout B U P) (e : T ≠ W) :
    Disjoint (Ioo r t) (Ioo u v) := by
  refine disjoint_left.mpr fun z hz wz => ?_
  rcases lt_trichotomy t v with lt | eq | gt
  · exact k.gap.clear t ⟨wz.1.trans hz.2,lt⟩ _ g.gap.right.mark g.gap.right.point
  · subst v
    exact disjoint_left.mp (q₀.disjoint g.hit.target k.hit.target e)
      g.hit.first.stop k.hit.first.stop
  · exact g.gap.clear v ⟨hz.1.trans wz.2,gt⟩ _ k.gap.right.mark k.gap.right.point

end MandelbrotArea.Periods.Renorm.Coverage.Surface
