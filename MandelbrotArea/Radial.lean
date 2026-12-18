module

public import MandelbrotArea.Atoms
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp

/-!
# Radial limits on the unit circle

At a direction w with w^q = -1 for at least one period, the scaled
radial limit is strictly negative. All resonant periods contribute
with the same sign.
-/

open Filter Set Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

public lemma radial_one (q : ℕ) (w : ℂ) :
    Tendsto (fun r : ℝ ↦ ((1-r:ℝ):ℂ) * piece q (r*w)) (𝓝[<] 1)
      (𝓝 (-2 * (share q w : ℂ))) := by
  have l : Tendsto (fun r : ℝ ↦ (r:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  by_cases e : w^q = -1
  · have nq : (q:ℂ) ≠ 0 := by exact_mod_cast (order_pos e).ne'
    have g := tendsto_finsetSum (Finset.range q) (fun i _ ↦ l.pow i)
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at g
    have h := (((l.pow q).const_mul ((-2:ℂ) * area q)).div g nq)
    rw [one_pow,mul_one] at h
    rw [share,ite_eq_left e,Complex.ofReal_div,Complex.ofReal_natCast,← mul_div_assoc]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have ne : (1:ℂ) - r ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show (1:ℝ) ≠ r from (show r < 1 from hr).ne'))
    simp only [Pi.div_apply]
    rw [piece,mul_pow,e,Complex.ofReal_sub,Complex.ofReal_one,mul_neg_one,← sub_eq_add_neg,
      ← mul_neg_geom_sum, div_mul_eq_div_div]
    field_simp
  · have ne : 1 + w^q ≠ 0 := by
      intro h
      exact e (eq_neg_of_add_eq_zero_right h)
    have p := (l.mul_const w).pow q
    rw [one_mul] at p
    have h := ((tendsto_const_nhds (x := (1:ℂ))).sub l).mul
      ((((p.const_mul 2).div (p.const_add 1) ne)).const_mul (area q:ℂ))
    simpa only [piece,share,ite_eq_right e,Complex.ofReal_sub,Complex.ofReal_one,sub_self,
      zero_mul,Complex.ofReal_zero,mul_zero,Pi.div_apply] using h

/-- Every radial weight can be recovered directly from B. -/
public theorem radial_limit {w : ℂ} (hw : ‖w‖ = 1) :
    Tendsto (fun r : ℝ ↦ ((1-r:ℝ):ℂ) * B (r*w)) (𝓝[<] 1) (𝓝 (-2*(atom w : ℂ))) := by
  simp only [B,atom,Complex.ofReal_tsum,← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (area_sum.mul_left 2)
    (fun q ↦ radial_one q w) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with r hr q
  exact scaled_bound hw hr.1.le hr.2 q

public theorem singular_direction {w : ℂ} (hw : ‖w‖ = 1) {q : ℕ} (e : w^q = -1) :
    ¬ ∃ v : ℂ, Tendsto (fun r : ℝ ↦ B (r*w)) (𝓝[<] 1) (𝓝 v) := by
  rintro ⟨v,hv⟩
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)) (a := 1)))
  rw [sub_self] at t
  have h := ((Complex.continuous_ofReal.tendsto 0).comp t).mul hv
  have he := tendsto_nhds_unique (radial_limit hw) h
  have ne := (atom_pos e).ne'
  simp [ne] at he

end
end MandelbrotArea.Periods
