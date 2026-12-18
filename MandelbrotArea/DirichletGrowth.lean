module

public import MandelbrotArea.AreaDisks
public import MandelbrotArea.KoebeGrowth
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Area control up to a logarithmic loss

The classical coefficient estimate in the Dirichlet space gives a
logarithmic cost even at arguments very close to the unit circle.
We retain the actual area of the image throughout.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace Dirichlet

variable {z : ℂ} {a : ℕ → ℂ} {S : ℝ}

public lemma finite (a : ℕ → ℂ) (z : ℂ) (s : Finset ℕ) :
    ‖∑ i ∈ s, a (i+1)*z^(i+1)‖^2 * π ≤
      (∑ i ∈ s, π*(i+1:ℝ)*‖a (i+1)‖^2) * ∑ i ∈ s, (‖z‖^2)^(i+1)/(i+1:ℝ) := by
  let f := fun i : ℕ ↦ √(i+1:ℝ)*‖a (i+1)‖
  let g := fun i : ℕ ↦ ‖z‖^(i+1)/√(i+1:ℝ)
  have m : ‖∑ i ∈ s, a (i+1)*z^(i+1)‖ ≤ ∑ i ∈ s, f i*g i := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl (fun i _ ↦ ?_))
    rw [norm_mul,norm_pow]
    unfold f g
    field_simp
  have k (i : ℕ) : g i^2 = (‖z‖^2)^(i+1)/(i+1:ℝ) := by
    unfold g
    rw [div_pow,Real.sq_sqrt (by positivity),← pow_mul,← pow_mul,
      mul_comm 2]
  have b (i : ℕ) : π*(i+1:ℝ)*‖a (i+1)‖^2 = f i^2 * π := by
    unfold f
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  simp_rw [b,← k]
  rw [← Finset.sum_mul,mul_right_comm _ π]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) m 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ f g))
    Real.pi_pos.le

public theorem displacement {x : ℂ}
    (v : HasSum (fun i : ℕ ↦ a (i+1)*z^(i+1)) x)
    (h : HasSum (fun i : ℕ ↦ π*(i+1:ℝ)*‖a (i+1)‖^2) S)
    (l : ‖z‖ < 1) : ‖x‖^2 * π ≤ S * (-Real.log (1-‖z‖^2)) := by
  have k := Real.hasSum_pow_div_log_of_abs_lt_one
    (by rw [abs_of_nonneg (sq_nonneg ‖z‖)]; nlinarith [norm_nonneg z] : |‖z‖^2| < 1)
  exact le_of_tendsto_of_tendsto ((v.norm.pow 2).mul_const π) (Tendsto.mul h k)
    (Eventually.of_forall (finite a z))

public theorem growth {f : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ f (ball 0 1)) (i : InjOn f (ball 0 1))
    (b : volume (f '' ball 0 1) ≠ ⊤) (v : z ∈ ball (0:ℂ) 1) :
    dist (f z) (f 0)^2 * π ≤ volume.real (f '' ball 0 1) * (-Real.log (1-‖z‖^2)) := by
  let a := fun n : ℕ ↦ iteratedDeriv n f 0 / n.factorial
  have t : HasSum (fun n : ℕ ↦ a n*z^n) (f z) := by
    refine (Complex.hasSum_taylorSeries_on_ball h.differentiableOn v).congr_fun (fun n ↦ ?_)
    simp only [smul_eq_mul,sub_zero,a,div_eq_mul_inv]
    ring
  have w : HasSum (fun n : ℕ ↦ a (n+1)*z^(n+1)) (f z - f 0) :=
    (hasSum_nat_add_iff (f := fun n : ℕ ↦ a n*z^n) 1).mpr (by simpa [a] using t)
  have o := hasSum_volume_image_ball_one h i b
  have d : HasSum (fun n : ℕ ↦ π*(n+1:ℝ)*‖a (n+1)‖^2) (volume.real (f '' ball 0 1)) := by
    have x := (hasSum_nat_add_iff (f:=fun n : ℕ ↦ π*n*‖a n‖^2) (g:=volume.real (f '' ball 0 1))
      1).mpr (by simpa [a] using o)
    simpa only [Nat.cast_add,Nat.cast_one] using x
  rw [dist_eq_norm]
  exact displacement w d (mem_ball_zero_iff.mp v)

end Dirichlet

end
end MandelbrotArea.Periods
