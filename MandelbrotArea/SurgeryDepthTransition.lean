module

public import MandelbrotArea.SurgeryCaptureLocation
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
# An exact relation between marked critical phases
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Depth

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

public theorem relation (c : ℂ) (h : 0 < i) (m : ℕ) :
    ‖dyn c (i+m)‖ * ‖(quad c)^[i] 0‖ =
      ‖dyn c i‖ * ‖(quad c)^[i+m] 0‖ * ‖Capture.derivative c i m‖ := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [← norm_mul,← norm_mul,← norm_mul]
  apply congrArg norm
  rw [Capture.derivative,zero_start,show i.succ+m = m+i+1 by omega,zero_start,
    dyn_succ,dyn_succ]
  have e : dyn c (m+i) = mulAt c (critical i c) m * dyn c i := by
    rw [critical_eq]
    exact NeutralCycle.weight_add c c m i
  rw [e]
  ring

public lemma range (l : 0 ≤ t) (h : t ≤ 1/32) :
    t^4 ≤ 1/16384 ∧ t^5 ≤ 1/16384 ∧ 784*t^4 ≤ t/2 := by
  have y := pow_le_pow_left₀ l h 3
  exact ⟨by linarith only [pow_le_pow_left₀ l h 4],
    by linarith only [pow_le_pow_left₀ l h 5],
    by linarith only [mul_le_mul_of_nonneg_right y l,l]⟩

public lemma power (l : 0 ≤ t) (h : 8 ≤ k*(1-t)) : t^k ≤ 1/32 := by
  have u : t^k ≤ Real.exp (-(k*(1-t))) := by
    rw [neg_mul_eq_neg_mul,show -(k:ℝ)*(1-t) = k*(t-1) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ l (by linarith only [Real.add_one_le_exp (t-1)]) k
  have j : 5*Real.log 2 ≤ k*(1-t) := by
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have y := u.trans (Real.exp_le_exp.mpr (neg_le_neg j))
  rw [Real.exp_neg (5*Real.log 2),show 5*Real.log 2 = (5:ℕ)*Real.log 2 by norm_num,
    Real.exp_nat_mul,Real.exp_log (by norm_num)] at y
  exact y.trans (by norm_num)

end Depth

end
end MandelbrotArea.Periods.Surgery
