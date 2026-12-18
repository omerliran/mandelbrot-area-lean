module

public import MandelbrotArea.SurgeryHorizonHarnack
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
# Logarithmic decay at complete periods inside the attracting chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

public lemma cycles (u : m = k*period G) (b : ‖z‖ ≤ Circuit.testRadius m) :
    ‖dyn (Dirichlet.g G z) m‖ ≤ 128*(m+1:ℝ)^2*‖z‖^k := by
  have h := Circuit.inner G m b
  have v := mem_ball_zero_iff.mpr (b.trans_lt (Circuit.valid m).2)
  rw [Arc.restrict G v,u,Nat.mul_div_cancel _ (period_pos G),Nat.mul_mod_left,
    show dyn (Dirichlet.g G z) 0 = 1 by rfl, norm_one,mul_one] at h
  simpa only [u] using h

public lemma decay (u : m = k*period G) (b : ‖z‖ ≤ Circuit.testRadius m)
    (l : 1/32 ≤ ‖z‖) (e : dyn (Dirichlet.g G z) m ≠ 0) :
    Real.log ‖dyn (Dirichlet.g G z) m‖ + k*(1-‖z‖) ≤ 127 + 2*Real.log (m+1) := by
  have y : 0 < ‖z‖ := by linarith only [l]
  have h := Real.log_le_log (norm_pos_iff.mpr e) (cycles u b)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith only [h,Real.log_le_sub_one_of_pos (show (0:ℝ) < 128 by norm_num),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos y) (Nat.cast_nonneg (α:=ℝ) k)]

public lemma amplitude (b : ‖z‖ ≤ Circuit.testRadius m) :
    Real.log ((32/(1-‖z‖))^7) ≤ 7*(63 + Real.log (m+1)) := by
  have y := sub_pos.mpr (b.trans_lt (Circuit.valid m).2)
  have l : 32/(1-‖z‖) ≤ 64*(m+1:ℝ) := by
    rw [div_le_iff₀ y]
    rw [Circuit.testRadius,le_sub_comm,div_le_iff₀ (by positivity)] at b
    linarith only [b]
  have h := Real.log_le_log (by positivity) l
  rw [Real.log_mul (by positivity) (by positivity)] at h
  rw [Real.log_pow]
  norm_num
  linarith only [h,Real.log_le_sub_one_of_pos (show (0:ℝ) < 64 by norm_num)]

end Horizon

end
end MandelbrotArea.Periods.Surgery
