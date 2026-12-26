module

public import MandelbrotArea.VisitWordBasic

/-!
# Realizing a record by a physical word and lifting its contacts
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {W M : Set ℂ} {D : ℂ → Set ℂ} {x a : ℂ} {n : ℕ} {s t : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}

public theorem usesRecord.word (u₀ : usesRecord E f R C a c₀ s t) :
    ∃ cE : ContinuousOn (E.leaf s) (Icc 0 1), ∃ ω,
      PhysicalWord f (Subset.refl _) cE 0 a t (stopMark c₀.1) ω ∧
      ω.length = c₀.1.length := by
  obtain ⟨h,ω,u,m,_⟩ := u₀
  exact ⟨Passage.leaf_cont (Passage.trimmed_base h),ω,u.word,m.stop.2.2⟩

public theorem DiskMatch.at_hit (p₀ : DiskMatch B x n M D)
    (d : Recovered x n P (E.physical J) G F) (l : s ∈ E.baseInterval) (j : s ∈ J)
    (g : DiskHit M D (E.leaf s) t a) : ∃ Y ∈ B.lifted P, E.rise G s t ∈ Y := by
  obtain ⟨Y,h,w,_⟩ := p₀.contact d l j g.time g.mark g.point
  exact ⟨Y,h,w⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
