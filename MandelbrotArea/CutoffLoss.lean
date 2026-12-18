module

public import MandelbrotArea.CutoffTotal
public import MandelbrotArea.GateRectangle
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial lower bounds for the error in both area tests

The interior estimate uses the multiplier strip on every component.
The exterior estimate uses slow passage near the main cusp.
-/

open Filter Set Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Grid
noncomputable section


variable {s : ℝ} {c : ℂ} {j n : ℕ}

public lemma must_escape (u : c ∈ region j (escaped j)) : ∃ m ≤ j, 2 < ‖critical m c‖ := by
  obtain ⟨k,hk,hit⟩ := mem_iUnion₂.mp u
  obtain ⟨_,m,t,large⟩ := (escaped_iff j k).mp hk
  refine ⟨m,t,?_⟩
  by_contra! h
  have close := cell_radius hit
  have b := (error_bound close close close m).1
  rw [(state _ _ _).1,(state _ _ _).1,← critical_eq,← critical_eq] at b
  have small : ‖critical m (corner j k)‖ ≤ 2 +
      error (corner j k) (corner j k) (2*mesh j) (2*mesh j) m := by
    linarith [norm_sub_norm_le (critical m (corner j k)) (critical m c),
      norm_sub_rev (critical m (corner j k)) (critical m c)]
  exact large.not_ge (pow_le_pow_left₀ (norm_nonneg _) small _)

public theorem outside_loss (p : 0 < s) (a : s ≤ 1/4) (d : (j+1:ℝ)*s ≤ 1) :
    3 * s^5 / 160000 ≤ 36 - volume.real M - (outside j:ℝ) := by
  have u : gate s ⊆ (square \ M) \ region j (escaped j) := by
    intro c h
    obtain ⟨e,f⟩ := gate_slow p a h
    refine ⟨⟨gate_square p a h,e⟩,fun v ↦ ?_⟩
    obtain ⟨m,l,w⟩ := must_escape v
    have g : (m:ℝ) ≤ j := by exact_mod_cast l
    have r := f m ((mul_le_mul_of_nonneg_right (add_le_add_left g 1) p.le).trans d)
    linarith
  have t := measureReal_mono (μ := volume) u
    (measure_ne_top_of_subset (sdiff_subset.trans sdiff_subset) square_finite)
  rwa [measureReal_sdiff (escaped_subset j) (region_measurable _ _)
    (measure_ne_top_of_subset sdiff_subset square_finite),gate_area p,exterior_area,
    ← outside_area] at t

public theorem inside_loss (p : 0 < n) (l : j ≤ n) :
    (3/4) * volume.real attracting ≤ (n:ℝ) * (volume.real attracting - (inside j:ℝ)) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast p
  have m : 0 < (n:ℝ) := by linarith
  let x := 1 - 3/(4*(n:ℝ))
  have x0 : 0 ≤ x := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have x1 : x < 1 := sub_lt_self _ (by positivity)
  have e : 1/4 ≤ x^n := by
    have f := one_add_mul_le_pow (show -2 ≤ x-1 by linarith) n
    rw [show 1+(x-1) = x by ring] at f
    refine le_trans ?_ f
    unfold x
    field_simp
    linarith
  have v := discount_linear x0 x1 (e.trans (pow_le_pow_of_le_one x0 x1.le l))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left v _) m.le)
  unfold x
  exact le_of_eq (by field_simp; ring)

end
end MandelbrotArea.Periods.Grid
