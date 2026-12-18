module

public import MandelbrotArea.SurgeryEarly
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
# Variation of the last phase is controlled by every earlier phase
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

@[expose] public def phase (j : ℕ) (f : ℂ → ℂ) (z : ℂ) := critical j (f z)

public lemma phase_analytic (h : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (phase j f) z := ((critical_entire j).analyticAt _).comp h

public lemma phase_step (h : AnalyticAt ℂ f z) (j : ℕ) :
    deriv (phase (j+1) f) z = 2 * critical j (f z) * deriv (phase j f) z + deriv f z := by
  have v := (((phase_analytic h j).differentiableAt.hasDerivAt.fun_pow 2).fun_add
    h.differentiableAt.hasDerivAt).deriv
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using! v

public lemma push_step (h : AnalyticAt ℂ f z) (l : j < n) :
    tail n (j+1) (f z) * deriv (phase (j+1) f) z =
      tail n j (f z) * deriv (phase j f) z + tail n (j+1) (f z) * deriv f z := by
  rw [phase_step h,Detector.tail_step l]
  ring

/-- A tail transports the parameter derivative of a critical phase.
Every one-step increment costs at most B times the parameter speed. -/
public lemma diskAt.speed (h : diskAt f c n B) (p : ‖z‖ < 1) (l : i ≤ j) (v : j ≤ n) :
    ‖tail n j (f z) * deriv (phase j f) z‖ ≤
      B * (‖deriv (phase i f) z‖ + ((j:ℝ)-i)*‖deriv f z‖) := by
  induction j, l using Nat.le_induction with
  | base =>
    rw [sub_self,zero_mul,add_zero,norm_mul]
    exact mul_le_mul_of_nonneg_right (h.tails v p) (norm_nonneg _)
  | succ j l ih =>
    rw [push_step (h.analytic _ (mem_ball_zero_iff.mpr p)) v,Nat.cast_add,Nat.cast_one]
    apply (norm_add_le _ _).trans
    have t := mul_le_mul_of_nonneg_right (h.tails v p) (norm_nonneg (deriv f z))
    rw [norm_mul (tail n (j+1) (f z))]
    linarith only [ih (by omega),t]

public lemma diskAt.final_speed (h : diskAt f c n B) (p : ‖z‖ < 1) (l : i ≤ n) :
    ‖deriv (phase n f) z‖ ≤ B * (‖deriv (phase i f) z‖ + ((n:ℝ)-i)*‖deriv f z‖) := by
  simpa only [tail, Nat.sub_self, product, one_mul] using h.speed p l le_rfl

end
end MandelbrotArea.Periods.Surgery
