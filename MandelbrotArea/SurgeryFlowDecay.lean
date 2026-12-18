module

public import MandelbrotArea.SurgeryFlowBoundary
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
# Exponential decay in the number of complete cycles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


public lemma cycles (G : ↑components) (w : ‖z‖ < 1) (k : ℕ) :
    (1-‖z‖)^2 * ‖dyn (Dirichlet.g G z) (k*period G)‖ ≤
      64 * (1-(1-‖z‖)/2)^k := by
  let r := 1-(1-‖z‖)/2
  have p : 0 < r := by unfold r; linarith only [norm_nonneg z]
  have y : r < 1 := by unfold r; linarith only [w]
  have q : ‖z‖ ≤ r := by unfold r; linarith only [w]
  have h := Circuit.multiplier G (k*period G) p y q
  rw [Arc.restrict G (mem_ball_zero_iff.mpr w),Nat.mul_div_cancel _ (period_pos G),
    Nat.mul_mod_left,show dyn (Dirichlet.g G z) 0 = 1 by rfl,norm_one,mul_one] at h
  have j := pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ r*r by
    unfold r
    linarith only [sq_nonneg (1-‖z‖)]) k
  rw [mul_pow] at j
  change _ ≤ 64*r^k
  apply le_of_mul_le_mul_right _ (pow_pos p k)
  rw [show 1-‖z‖ = 2*(1-r) by unfold r; ring]
  linarith only [h,j]

public theorem decay (G : ↑components) (w : ‖z‖ < 1) (k : ℕ)
    (e : dyn (Dirichlet.g G z) (k*period G) ≠ 0) :
    Real.log ‖dyn (Dirichlet.g G z) (k*period G)‖ + k*(1-‖z‖)/2 ≤
      63 - 2*Real.log (1-‖z‖) := by
  have t := sub_pos.mpr w
  have d := norm_pos_iff.mpr e
  have p : 0 < 1-(1-‖z‖)/2 := by linarith only [norm_nonneg z]
  have h := Real.log_le_log (mul_pos (pow_pos t 2) d) (cycles G w k)
  rw [Real.log_mul (by positivity) d.ne',Real.log_pow,Real.log_mul
    (by norm_num) (by positivity),Real.log_pow] at h
  norm_num at h
  linarith only [h,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos p)
    (Nat.cast_nonneg (α:=ℝ) k),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64)]

end Flow

end
end MandelbrotArea.Periods.Surgery
