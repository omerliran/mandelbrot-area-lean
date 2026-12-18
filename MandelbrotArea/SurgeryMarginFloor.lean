module

public import MandelbrotArea.SurgeryMarginLog
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Linear radial control of every reciprocal prefix derivative on the full omitted-center disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Margin

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public lemma power (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c (Dirichlet.g H z) < d) (v : ‖z‖ < 1) (j : i ≤ n)
    (p : 0 ≤ A) (r : 10^24*d*i ≤ A*n*(d-dist c (Dirichlet.g H z))) :
    1 ≤ Real.exp A * ‖z‖^(i/period H) := by
  by_cases k : period H ≤ i
  · have a := logarithm s h l v (k.trans j)
    have u : 0 < ‖z‖ := by
      by_contra! b
      have e := norm_eq_zero.mp (le_antisymm b (norm_nonneg _))
      rw [e,show Dirichlet.g H 0 = (central H).val from (inverseBranch _).center] at l
      exact l.not_ge (Threshold.away h (k.trans j))
    have y := mul_le_mul_of_nonneg_left a (times_nonneg i H)
    have D := dist_nonneg.trans_lt l
    have E := mul_le_mul_of_nonneg_left (Approach.period_upper i H)
      (by positivity : 0 ≤ 10^24*d)
    have q : 0 < (n:ℝ) := by exact_mod_cast (period_pos H).trans_le (k.trans j)
    rw [← Real.log_le_log_iff one_pos (by positivity),Real.log_one,
      Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    change 0 ≤ A+times i H*Real.log ‖z‖
    apply le_of_mul_le_mul_left _ (mul_pos q (sub_pos.mpr l))
    linarith only [y,E,r]
  rw [Nat.div_eq_of_lt (not_le.mp k),pow_zero,mul_one]
  exact Real.one_le_exp p

public theorem lower (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c x < d) (j : i ≤ n)
    (p : 0 ≤ A) (r : 10^24*d*i ≤ A*n*(d-dist c x)) :
    1 ≤ Real.exp A * (((i:ℝ)+1)^3 * ‖dyn x i‖) := by
  by_cases u : x ∈ lemniscate 3 i
  · have m := lemniscate_sub le_rfl i u
    rw [← components_cover] at m
    obtain ⟨H,e⟩ := mem_iUnion.mp m
    rw [← Dirichlet.image] at e
    obtain ⟨z,v,rfl⟩ := e
    have q := mem_ball_zero_iff.mp v
    exact (power s h l q j p r).trans
      (mul_le_mul_of_nonneg_left (cubic_interior H q i) (Real.exp_pos _).le)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp p) (le_of_not_gt u)

public theorem full (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c x < d) (j : i ≤ n) :
    1 ≤ Real.exp (10^24*d/(d-dist c x)) * (((i:ℝ)+1)^3 * ‖dyn x i‖) := by
  have p := sub_pos.mpr l
  have q := dist_nonneg.trans_lt l
  apply lower s h l j (by positivity)
  rw [mul_right_comm _ (n:ℝ),div_mul_cancel₀ _ p.ne']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast j) (by positivity)

end Margin

end
end MandelbrotArea.Periods.Surgery
