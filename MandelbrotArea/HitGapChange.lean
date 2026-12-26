module

public import MandelbrotArea.HitGapBasic

/-!
# An arrival from another lifted component gives an essential gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P G : ℂ → ℂ} {U T M : Set ℂ} {D : ℂ → Set ℂ}
  {s r t : ℝ} {h : ℕ} {a₀ b₀ : ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}

public theorem HitGap.essential (g : HitGap E B P G J h T M D s r t a₀ b₀)
    (q₀ : PuncturedLayout B U P) (c : ContinuousOn (E.leaf s) (Icc 0 1))
    (l : ReturnsOn E B P G s f) :
    ¬ Peripheral M (g.gap.path c f (Subset.refl _)) := by
  intro per
  obtain ⟨Y, y, start⟩ := (B.lifted_iff P g.start.1).mpr g.start.2.1
  have ne : Y ≠ T := fun e ↦ g.start.2.2 (e ▸ start)
  have finish := l c r t a₀ b₀ g.gap per Y y start
  exact disjoint_left.mp (q₀.disjoint y g.hit.target ne) finish g.hit.first.stop

end MandelbrotArea.Periods.Renorm.Coverage.Surface
