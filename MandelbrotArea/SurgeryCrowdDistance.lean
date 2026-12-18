module

public import MandelbrotArea.SurgeryCrowdGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Loss at an older attracting component outside the local disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Crowd

open Visits Cluster Circuit
open scoped Classical
variable {H G : ↑components} {I J : Finset (↑components)} {d t₀ : ℝ}

public lemma center_square (s : c ∉ attracting) (G : ↑components)
    (v : ‖z‖ < 1) (h : dist (Dirichlet.g G z) c ≤ R) :
    (1-‖z‖)^2 * dist c (central G).val ≤ 4*R := by
  have b := center_distance s G v
  rw [Univalent.stretch,div_pow,div_mul_eq_mul_div,le_div_iff₀
    (sq_pos_of_pos (sub_pos.mpr v)),dist_comm _ (Dirichlet.g G z),mul_comm] at b
  have w := pow_le_pow_left₀ (by positivity) (show 1+‖z‖ ≤ 2 by linarith only [v]) 2
  norm_num at w
  exact b.trans (mul_le_mul w h dist_nonneg (by norm_num))

public lemma center_half (s : c ∉ attracting) (G : ↑components)
    (h : dist (Dirichlet.g G z) c ≤ R) (a : 2*R < dist c (central G).val) :
    1/32 ≤ ‖z‖ := by
  by_contra! y
  have k := disk_increment s G (show ‖z‖ ≤ 1/2 by linarith only [y])
  have u := center_dist_pos s G
  linarith only [k,h,a,dist_triangle_left c (central G).val (Dirichlet.g G z),
    mul_lt_mul_of_pos_left y u]

public lemma rim (s : c ∉ attracting) (v : ‖z‖ < 1)
    (p : 0 < d) (e : 0 ≤ L) (b : 0 ≤ B)
    (h : dist (Dirichlet.g G z) c ≤ L*d)
    (j : (times n G)^2*d ≤ L*B^2*dist c (central G).val) :
    times n G * (1-‖z‖) ≤ 2*L*B := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ p
  have a := center_square s G v h
  have k := mul_le_mul_of_nonneg_right j (sq_nonneg (1-‖z‖))
  linarith only [k,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ L*B^2)]

public lemma rim_exp (j : i ≤ n) (w : 1/32 ≤ ‖z‖) (v : ‖z‖ < 1)
    (h : times n G * (1-‖z‖) ≤ 2*L*B) :
    1 ≤ Real.exp (64*L*B) * ‖z‖^(i/period G) := by
  have p : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) w
  have k := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at k
  have a : ‖z‖⁻¹-1 ≤ 32*(1-‖z‖) := by
    apply le_of_mul_le_mul_right _ p
    rw [sub_mul,inv_mul_cancel₀ p.ne']
    linarith only [mul_le_mul_of_nonneg_left w (sub_nonneg.mpr v.le)]
  have b := mul_le_mul_of_nonneg_left k (times_nonneg i G)
  have q := mul_le_mul_of_nonneg_left a (times_nonneg i G)
  have r := (mul_le_mul_of_nonneg_right (times_mono j G) (sub_nonneg.mpr v.le)).trans h
  rw [← Real.log_le_log_iff one_pos (by positivity),Real.log_one,
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_pow]
  change 0 ≤ 64*L*B + times i G * Real.log ‖z‖
  linarith only [b,q,r]

end Crowd

end
end MandelbrotArea.Periods.Surgery
