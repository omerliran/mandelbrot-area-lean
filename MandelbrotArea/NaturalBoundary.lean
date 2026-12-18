module

public import MandelbrotArea.Radial
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Lambert cancellation has a natural boundary

Every arc contains a direction whose radial limit after scaling is
nonzero. No continuous function on a neighborhood can agree on the
intersection with the unit disk.
-/

open Filter Set Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

public lemma resonant_near {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ ball z r, ‖w‖ = 1 ∧ ∃ q : ℕ, w^q = -1 := by
  have cont : Continuous (fun t : ℝ ↦ z*Complex.exp (t*Complex.I)) :=
    continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0)) r hr
  obtain ⟨q,hq⟩ := exists_nat_gt (π / δ)
  have pos : 0 < (q:ℝ) := (by positivity : 0 < π/δ).trans hq
  have nq : (q:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  let a := -(z^q)⁻¹
  have ua : ‖a‖ = 1 := by simp [a,norm_pow,hz]
  let t := a.arg / q
  have ht : |t| < δ := by
    rw [show |t| = |a.arg| / (q:ℝ) by unfold t; rw [abs_div,abs_of_pos pos]]
    rw [div_lt_iff₀ pos, mul_comm]
    exact (Complex.abs_arg_le_pi a).trans_lt ((div_lt_iff₀ hδ).mp hq)
  refine ⟨z * Complex.exp (t * Complex.I), ?_, ?_, q, ?_⟩
  · apply mem_ball.mpr
    simpa using near (x := t) (by simpa using ht)
  · rw [norm_mul,hz,Complex.norm_exp_ofReal_mul_I,one_mul]
  · have e : (q:ℂ) * ((t:ℂ)*Complex.I) = a.arg * Complex.I := by
      unfold t
      push_cast
      field_simp
    have he := Complex.norm_mul_exp_arg_mul_I a
    rw [ua,Complex.ofReal_one,one_mul] at he
    rw [mul_pow,← Complex.exp_nat_mul,e,he]
    have nz := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [hz]; norm_num)
    rw [show a = -(z^q)⁻¹ from rfl, mul_neg, mul_inv_cancel₀ (pow_ne_zero _ nz)]

/-- Even a continuous extension across a single arc is impossible. -/
public theorem natural_boundary {z : ℂ} (hz : ‖z‖ = 1) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ G : ℂ → ℂ, ContinuousOn G (ball z R) ∧
      EqOn G B (ball z R ∩ ball (0:ℂ) 1) := by
  rintro ⟨G,hG,eq⟩
  obtain ⟨w,hw,uw,q,e⟩ := resonant_near hz hR
  have l : Tendsto (fun r : ℝ ↦ (r:ℂ)*w) (𝓝[<] 1) (𝓝 w) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const w).mono_left
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  apply singular_direction uw e
  refine ⟨G w, ((hG.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp l).congr' ?_⟩
  filter_upwards [l.eventually (isOpen_ball.eventually_mem hw),
    Ioo_mem_nhdsLT zero_lt_one] with r hr h
  refine eq ⟨hr,?_⟩
  rw [mem_ball,dist_zero_right,norm_mul,uw,mul_one,Complex.norm_real,Real.norm_of_nonneg h.1.le]
  exact h.2

end
end MandelbrotArea.Periods
