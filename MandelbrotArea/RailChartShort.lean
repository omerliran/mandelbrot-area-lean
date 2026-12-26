module

public import MandelbrotArea.RailChartBasic

/-!
# Short rails avoid every lifted disk outside the prefix pool
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {J : Set ℝ} {a b u v : ℝ} {h : ℕ}
  {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {G P : ℂ → ℂ} {Y Z : Set ℂ}

public theorem short_in_pool (l : EarlyHit E B P G J h Z a u)
    (r₀ : EarlyHit E B P G J h Z b v) (p : Y ∈ B.lifted P)
    (q : (Y ∩ E.shortRails G a b u v).Nonempty) :
    Y ∈ E.prefixPool B P G (EarlyHit E B P G J h Z) := by
  obtain ⟨_, y, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩ := q
  · exact ⟨a, u, l, p, t, Ico_subset_Icc_self ht, y⟩
  · exact ⟨b, v, r₀, p, t, Ico_subset_Icc_self ht, y⟩

public theorem short_avoids (l : EarlyHit E B P G J h Z a u)
    (r₀ : EarlyHit E B P G J h Z b v) (p : Y ∈ B.lifted P)
    (q : Y ∉ E.prefixPool B P G (EarlyHit E B P G J h Z)) :
    Disjoint Y (E.shortRails G a b u v) := by
  by_contra meet
  exact q (short_in_pool l r₀ p (not_disjoint_iff_nonempty_inter.mp meet))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
