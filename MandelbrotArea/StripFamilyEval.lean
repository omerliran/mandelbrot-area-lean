module

public import MandelbrotArea.StripFamilyBasic

/-!
# Evaluating the indexed sheets at any point of the disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx ι : Type} {B : Layout Idx} {x y z : ℂ} {n : ℕ} {Φ : ι → ℂ → ℂ}

private theorem index_agree {F G : ℂ → ℂ} (a : RawSheet x n B.proj F)
    (b : RawSheet x n B.proj G) (m : Disjoint B.region (rawPost x n))
    (k : z ∈ disk) (e : F z = G z) : EqOn F G disk :=
  raw_unique (x := x) n (convex_ball (0 : ℂ) 1).isPreconnected
    a.analytic.continuousOn b.analytic.continuousOn
    (fun t u => (a.over t u).trans (b.over t u).symm)
    (fun _ u => b.clear B.cover m u) k e

public theorem SheetIndex.inject (d : SheetIndex B x n Φ)
    (m₀ : Disjoint B.region (rawPost x n)) (k : z ∈ disk) :
    Injective fun j => Φ j z := by
  intro i j e
  exact d.unique (index_agree (d.sheet i) (d.sheet j) m₀ k e center_disk)

public theorem SheetIndex.reaches (d : SheetIndex B x n Φ)
    (m₀ : Disjoint B.region (rawPost x n)) (k : z ∈ disk)
    (e : (quad x)^[n] y = B.proj z) : ∃ j, Φ j z = y := by
  obtain ⟨F,a,v⟩ := rawSheet_through B.cover m₀ k e
  obtain ⟨j,w⟩ := d.full (F 0) (a.over 0 center_disk)
  exact ⟨j, (index_agree (d.sheet j) a m₀ center_disk w k).trans v⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
