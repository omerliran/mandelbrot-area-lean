module

public import MandelbrotArea.TraceRotations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
import Ray.Analytic.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A natural boundary for the inverse derivative series

Every sufficiently large concentric circle has arbitrarily large
maximum modulus on every fixed open arc. Only return periods and
absolute summability away from their multiples are used.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm
variable {t u : ℂ} {r R B : ℝ}

public lemma round_roots (p : 0 < q) (a : ‖z‖ = 1) (d : ‖w‖ = 1) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ t^q = 1 ∧ dist (t*w) z ≤ π / (q:ℝ) := by
  let x := z / w
  have u : ‖x‖ = 1 := by rw [show x = z / w from rfl,norm_div,a,d,div_one]
  have y : x * w = z := div_mul_cancel₀ _ (norm_ne_zero_iff.mp (d.trans_ne one_ne_zero))
  let b := (x^q)⁻¹
  have v : ‖b‖ = 1 := by simp [b,norm_pow,u]
  let r := b.arg / (q:ℝ)
  have m : 0 < (q:ℝ) := by exact_mod_cast p
  have k : (q:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  refine ⟨x * Complex.exp (r * Complex.I),?_,?_,?_⟩
  · rw [norm_mul,u,Complex.norm_exp_ofReal_mul_I,one_mul]
  · have j : (q:ℂ) * ((r:ℂ)*Complex.I) = b.arg * Complex.I := by
      unfold r
      push_cast
      field_simp
    have e := Complex.norm_mul_exp_arg_mul_I b
    rw [v,Complex.ofReal_one,one_mul] at e
    rw [mul_pow,← Complex.exp_nat_mul,j,e]
    exact mul_inv_cancel₀ (pow_ne_zero q (norm_ne_zero_iff.mp (u.trans_ne one_ne_zero)))
  rw [mul_right_comm,y,dist_eq_norm,← mul_sub_one,norm_mul,a,one_mul,
    mul_comm (r:ℂ) Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,show r = b.arg / (q:ℝ) from rfl,abs_div,abs_of_pos m]
  exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) m.le

public lemma fine_level (s : InfiniteReturns c) (a : 0 < R) :
    ∃ q U V, Level c q U V ∧ π / (q:ℝ) < R := by
  obtain ⟨i,b⟩ := exists_nat_gt (π/R)
  obtain ⟨q,l,U,V,v⟩ := frequently_atTop.mp (Envelope.infinite_iff.mp s) i
  have k : 0 < (q:ℝ) := by exact_mod_cast v.pos
  exact ⟨q,U,V,v,(div_lt_iff₀ k).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ a).mp (b.trans_le (by exact_mod_cast l)))⟩

public theorem large_arc (s : InfiniteReturns c) (a : ‖z‖ = 1) (d : 0 < R) (B : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∃ u : ℂ, ‖u‖ = r ∧ dist u z < R ∧ B < ‖determinant c u‖ := by
  obtain ⟨q,U,V,v,k⟩ := fine_level s (half_pos d)
  let K := Real.exp (2 * ∑' n, rotationCost c q n)
  have e : 0 < K := Real.exp_pos _
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    Ioo_mem_nhdsLT (show 1-R/2 < 1 by linarith),large_circle s (K*B)] with r p y b
  obtain ⟨w,o,g⟩ := b
  obtain ⟨t,h,l,j⟩ := round_roots v.pos a o
  have x : ‖(r:ℂ)*w‖ = r := by rw [norm_mul,o,mul_one,Complex.norm_real,Real.norm_of_nonneg p.1.le]
  refine ⟨t*(r*w),by rw [norm_mul,h,one_mul,x],?_,
    lt_of_mul_lt_mul_left (g.trans_le (rotated_det s v (x.trans_lt p.2) h l)) e.le⟩
  apply (dist_triangle _ (t*w) _).trans_lt
  rw [dist_eq_norm,← mul_sub,← sub_one_mul,norm_mul,h,one_mul,norm_mul,o,mul_one,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr p.2)]
  linarith only [y.1,j,k]

public theorem no_bounded_arc (s : InfiniteReturns c) (a : ‖z‖ = 1) (d : 0 < R) (B : ℝ) :
    ∃ u ∈ ball z R ∩ ball (0:ℂ) 1, B < ‖determinant c u‖ := by
  obtain ⟨r,⟨u,f,v,g⟩,b⟩ := ((large_arc s a d B).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact ⟨u,⟨mem_ball.mpr v,mem_ball_zero_iff.mpr (f.trans_lt b.2)⟩,g⟩

public theorem natural_boundary (s : InfiniteReturns c) (a : ‖z‖ = 1) (d : 0 < R) :
    ¬ ∃ g : ℂ → ℂ, ContinuousOn g (ball z R) ∧
      EqOn g (determinant c) (ball z R ∩ ball (0:ℂ) 1) := by
  rintro ⟨g,h,l⟩
  have v := (h.continuousAt (ball_mem_nhds z d)).norm.eventually
    (gt_mem_nhds (lt_add_one ‖g z‖))
  obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp (v.and (ball_mem_nhds z d))
  obtain ⟨u,⟨m,n⟩,b⟩ := no_bounded_arc s a p (‖g z‖+1)
  rw [← l ⟨(k m).2,n⟩] at b
  exact b.not_ge (le_of_lt (k m).1)

end
end MandelbrotArea.Periods.Susceptibility
