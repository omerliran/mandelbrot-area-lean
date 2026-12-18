module

public import MandelbrotArea.RescaleObstacle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# Two boundary estimates for the logarithmic barrier
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

@[expose] public def step := Real.exp (-1024)

public lemma step_pos : 0 < step := Real.exp_pos _

public lemma step_small : step < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

namespace Obstacle
variable (h : Obstacle c S step g n)
include h

public lemma compare (v : c ∈ S) (p : 0 < r) (t : r^n ≤ ‖g z‖) :
    Real.log ‖g c‖ - Real.log ‖g z‖ ≤ n * Real.log (step*6/r) := by
  have y := step_pos
  have b := Real.log_le_log (norm_pos_iff.mpr (h.off c v)) h.low
  have e := Real.log_le_log (pow_pos p n) t
  rw [Real.log_pow] at b e
  rw [Real.log_div (by positivity) p.ne',mul_sub]
  exact sub_le_sub b e

public lemma near (v : c ∈ S) (w : z ∈ S) :
    Real.log ‖g c‖ - Real.log ‖g z‖ ≤ n * 23 := by
  have y := step_pos
  have t := h.compare v (by positivity : 0 < step/4) (h.floor z w)
  rw [show step*6/(step/4) = 24 by field_simp; ring] at t
  exact t.trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]) (Nat.cast_nonneg _))

public lemma far (v : c ∈ S) (w : z ∈ S) (e : dist z c = 1) :
    Real.log ‖g c‖ - Real.log ‖g z‖ ≤ n * (-1000) := by
  have y := step_pos
  have t := h.compare v (by norm_num : (0:ℝ)<1/2) (h.edge z w e)
  rw [show step*6/(1/2) = step*12 by ring,Real.log_mul y.ne' (by norm_num),
    step,Real.log_exp] at t
  exact t.trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]) (Nat.cast_nonneg _))

end Obstacle

public lemma weigh (a : 0 < A) (b : 0 < n) (v : s ≤ n * T) :
    A/(64*n)*s ≤ A*T/64 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast b
  exact (mul_le_mul_of_nonneg_left v
    (by positivity : 0 ≤ A/(64*(n:ℝ)))).trans_eq (by field_simp)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
