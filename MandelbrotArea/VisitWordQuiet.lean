module

public import MandelbrotArea.VisitWordBasic

/-!
# A quiet connector meets only its initial lifted component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U M Y : Set ℂ} {D : ℂ → Set ℂ}
  {x a : ℂ} {n : ℕ} {s α β : ℝ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}

public theorem Connector.only_lift [Finite Idx]
    (w : Connector f (Subset.refl _) cE α β a)
    (p₀ : DiskMatch B x n M D) (d : Recovered x n P (E.physical J) G F)
    (q₀ : PuncturedLayout B U P) (l : s ∈ E.baseInterval) (j : s ∈ J)
    (u₀ : ReturnsOn E B P G s f) (v₀ : Y ∈ B.lifted P) (m : E.rise G s α ∈ Y) :
    E.seen B P G s α β ⊆ {Y} := by
  rintro Z ⟨v, t, k, h⟩
  change Z = Y
  by_contra ne
  have sub : Icc α β ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc w.left.time.1 w.right.time.2
  have other : E.rise G s t ∈ B.others P Y :=
    ⟨d.rise_into l j (sub k), Layout.lifted_exterior v h,
      disjoint_left.mp (q₀.disjoint v v₀ ne) h⟩
  obtain ⟨r, hr, b, hb, y, z, g, i, o⟩ := p₀.change d q₀ l j v₀ sub m k other
  exact o (u₀ cE r b y z g (w.peripheral hr.1 hb.2 g) Y v₀ i)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
