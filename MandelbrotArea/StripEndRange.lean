module

public import MandelbrotArea.StripEndGrowth

/-!
# Representatives and distances on one horizontal period
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {K : Set ℂ} {f : ℂ → ℂ} {t p : ℝ} {x : ℂ}

public theorem StripEnd.level_rep (d : StripEnd f K p) (h : 0 < t) (l : t < 1)
    (m : x ∈ stripLevel f t) : ∃ u ∈ Icc 0 p, f (hline t u) = x := by
  obtain ⟨v,rfl⟩ := m
  obtain ⟨n,u,j,e⟩ := reduce_point d.pos (hline t v)
  rw [hline_im] at e
  change _ = hline t u at e
  refine ⟨u,j,?_⟩
  rw [← e]
  exact d.periodic (hline_in ⟨h,l⟩ v) n

public theorem hline_dist (t a b : ℝ) : dist (hline t a) (hline t b) = |a-b| := by
  rw [hline,hline,dist_add_right,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
