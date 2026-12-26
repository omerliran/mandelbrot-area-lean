module

public import MandelbrotArea.DoubleReturnBasic

/-!
# The two signs of the physical strip fill the chosen return source
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {S : Layout (Fin (m+1))} {x : ℂ} {K : Set ℂ} {h : ℝ} {H g : ℂ → ℂ}

public theorem ReturnStrip.source (d : ReturnStrip S x K h H g) (c₀ : ∃ Q, ClosedChart Q K) :
    chosenSource x (S.pool 0 h) H = filledStrip g K h := by
  obtain ⟨_,inc,back⟩ := d.pair.sets d.inv
  refine Subset.antisymm ?_ (union_subset inc ?_)
  · intro y hy
    rcases d.inv.maps hy with a | ⟨z,hz,eq⟩
    · exact .inl (back y hy a)
    have same : quad x y = quad x (g z) := by
      rw [← d.inv.back hy, ← eq, d.agree z hz]
    have sq : y^2 = (g z)^2 := add_right_cancel same
    right
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exact ⟨z,hz,e.symm⟩
    have j := band_thin (d.small.trans (half_lt_self one_pos)).le hz
    exact ⟨z+S.width 0,(band_shift _ _ _).mpr hz,(d.switch c₀ z j).trans e.symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨S.strip 0 z,.inr (mem_image_of_mem _ hz),(d.agree z hz).symm⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
