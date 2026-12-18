module

public import MandelbrotArea.CubicArea
public import MandelbrotArea.CubicScale
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Liouville

/-!
# Absolute majorants for the cubic series

Cauchy estimation on a radius-six circle works also after replacing
the normalized coefficients by their absolute values. This second
use is essential to justify separating and reordering all products.
-/

open Filter Set Metric Function MeasureTheory MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

public structure Small (x y : ℂ) : Prop where
  left : ‖x‖ ≤ 1/24
  right : ‖y‖ ≤ 1/300

public lemma Label.bounds (a : Label) : Small a.x a.y := ⟨a.x_bound,a.small.2⟩

namespace Small

variable {x y : ℂ} (e : Small x y)
include e

public lemma abs : Small (‖x‖:ℂ) (‖y‖:ℂ) := by
  constructor
  · simpa using e.left
  · simpa using e.right

public lemma denom {z : ℂ} (d : ‖z‖ ≤ 6) : 5/8 ≤ ‖kernel x y z‖ := by
  have a : ‖x+y*z‖ ≤ 1/24+1/300*6 := by
    refine (norm_add_le _ _).trans (add_le_add e.left ?_)
    rw [norm_mul]
    exact mul_le_mul e.right d (norm_nonneg _) (by norm_num)
  have t := norm_sub_norm_le 1 (z*(x+y*z))
  rw [norm_one,norm_mul] at t
  unfold kernel
  linarith [mul_le_mul d a (norm_nonneg _) (by norm_num)]

public lemma cauchy (n k : ℕ) :
    ‖trinomial x y n k‖ ≤ (8/5)^(n+1) / 6^k := by
  let f : ℂ → ℂ := fun z ↦ (kernel x y z)⁻¹^(n+1)
  have h : DiffContOnCl ℂ f (ball 0 6) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have p := e.denom (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz))
    have b : AnalyticAt ℂ (kernel x y) z := by unfold kernel; fun_prop
    exact ((b.fun_inv (norm_pos_iff.mp (by linarith))).fun_pow _).differentiableAt.differentiableWithinAt
  have m (z : ℂ) (hz : z ∈ sphere (0:ℂ) 6) : ‖f z‖ ≤ (8/5:ℝ)^(n+1) := by
    have v := e.denom (mem_sphere_zero_iff_norm.mp hz).le
    rw [show f z = (kernel x y z)⁻¹^(n+1) from rfl,norm_pow,norm_inv]
    exact pow_le_pow_left₀ (by positivity) (by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith) _
  rw [← trinomial_eq,coeff,norm_div,Complex.norm_natCast]
  have b := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num) h m
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
  convert b using 1
  · rfl
  · ring

public lemma part_bound (n h : ℕ) :
    ‖part x y h n‖ ≤ 8/5 * 6^h * (4/15)^n := by
  rw [part]
  split
  next t =>
    apply (e.cauchy n (n-h)).trans
    rw [div_le_iff₀ (by positivity),mul_right_comm _ ((4/15:ℝ)^n),mul_assoc (8/5:ℝ),
      ← pow_add,Nat.add_sub_of_le t,mul_assoc,← mul_pow,pow_succ']
    norm_num
  next => simp only [norm_zero]; positivity

end Small

namespace Label
variable (a : Label)

public theorem coefficient_bound (n : ℕ) :
    ‖cubicCoeff a.x a.y a.u a.v n‖ ≤ ((1/2)*(4/15)^n) / (n+1:ℝ) := by
  rw [cubicCoeff,norm_div,show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
    simpa using Complex.norm_natCast (n+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have j := a.bounds.part_bound n 0
  have k := a.bounds.part_bound n 1
  linarith [mul_le_mul a.u_bound j (norm_nonneg _) (by norm_num),
    mul_le_mul a.v_bound k (norm_nonneg _) (by norm_num),norm_nonneg (part a.x a.y 0 n)]

public theorem majorant (n : ℕ) : a.mass n ≤ (π/4) * (16/225)^n := by
  have b := pow_le_pow_left₀ (norm_nonneg _) (a.coefficient_bound n) 2
  rw [div_pow,mul_pow,← pow_mul,mul_comm n 2,pow_mul,
    show ((4:ℝ)/15)^2 = 16/225 by norm_num] at b
  have d := mul_le_mul_of_nonneg_left b (show 0 ≤ π*(n+1:ℝ) by positivity)
  apply d.trans
  have p : 0 ≤ π*(16/225)^n := by positivity
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

end Label

end
end MandelbrotArea.Three
