module

public import MandelbrotArea.SurgeryStripLocality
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
# Marks belonging to components whose centers lie outside the local disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Strip

open Visits
open scoped Classical
open Crowd Circuit
open Expansion

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


namespace Local
variable (u₀ : Local c n R A)
include u₀

public theorem rim (a : 1 ≤ L) (v : R ≤ L*(R-dist c (Dirichlet.g G z)))
    (w : ‖z‖ < 1) (h : R < dist c (central G).val) :
    times n G * (-Real.log ‖z‖) ≤ 10^25*L*A := by
  obtain ⟨j,_,e,b⟩ := u₀.clear
  have p := u₀.pos
  have q := one_pos.trans_le a
  have l := one_pos.trans_le u₀.large
  have m := pos_of_mul_pos_right (p.trans_le v) q.le
  rcases le_or_gt (period G) j with k|k
  · have r := Margin.logarithm u₀.outside e (sub_pos.mp m) w k
    have y := mul_le_mul_of_nonneg_left r (times_nonneg n G)
    have g : 1 ≤ (j:ℝ) := by exact_mod_cast (period_pos G).trans_le k
    have f : (n:ℝ) ≤ 4*A*j := by
      linarith only [b,mul_le_mul_of_nonneg_left g l.le]
    have d := mul_le_mul_of_nonneg_left ((Approach.period_upper n G).trans f) p.le
    have t := mul_le_mul_of_nonneg_right d (by norm_num : (0:ℝ) ≤ 10^24)
    have Y := mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ A*(j:ℝ))
    apply le_of_mul_le_mul_left _ (mul_pos (one_pos.trans_le g) m)
    linarith only [y,t,Y,mul_nonneg (mul_nonneg p.le l.le) (Nat.cast_nonneg (α:=ℝ) j)]
  have y := low_mark u₀.outside a h v
  have j₀ := pos_of_mul_pos_right (one_pos.trans_le y) (by positivity)
  have r := Real.log_le_sub_one_of_pos (inv_pos.mpr j₀)
  rw [Real.log_inv] at r
  have Z : ‖z‖⁻¹ ≤ 16*L := (inv_le_iff_one_le_mul₀ j₀).mpr y
  have W : times n G ≤ 2*A := by
    apply le_of_mul_le_mul_right _ (show 0 < (period G:ℝ) by exact_mod_cast period_pos G)
    refine (Approach.period_upper n G).trans (b.trans ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast k) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (show -Real.log ‖z‖ ≤ 16*L by linarith only [r,Z])
    (times_nonneg n G),mul_le_mul_of_nonneg_right W q.le,mul_nonneg q.le l.le]

public lemma rim_power (a : 1 ≤ L) (v : R ≤ L*(R-dist c (Dirichlet.g G z)))
    (w : ‖z‖ < 1) (h : R < dist c (central G).val) (k : i ≤ n) :
    1 ≤ Real.exp (10^25*L*A) * ‖z‖^(i/period G) := by
  have q := one_pos.trans_le a
  have y := low_mark u₀.outside a h v
  have e := pos_of_mul_pos_right (one_pos.trans_le y) (by positivity)
  rw [← Real.log_le_log_iff one_pos (by positivity),Real.log_one,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow]
  change 0 ≤ _ + times i G * _
  linarith only [u₀.rim a v w h,mul_le_mul_of_nonneg_right (times_mono k G)
    (neg_nonneg.mpr (Real.log_nonpos e.le w.le))]

end Local

end Strip

end
end MandelbrotArea.Periods.Surgery
