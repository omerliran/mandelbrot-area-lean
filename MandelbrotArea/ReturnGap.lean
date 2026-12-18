module

public import MandelbrotArea.MovingReturnGap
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A gap estimate from just one noncentral return

The estimate for the multiplier derivative times the free parameter
radius involves neither the period nor the location of the return.
Only the product of its modulus and the terminal derivative remains.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

@[expose] public def separationCost (t : ℝ) :=
  4224 * t^2 * (Real.log (1+65536*t^2) + 12)

public lemma separationCost_pos (a : 0 < t) : 0 < separationCost t := by
  have b := Real.log_nonneg (show 1 ≤ 1+65536*t^2 by linarith [sq_nonneg t])
  unfold separationCost
  positivity

public lemma separationCost_mono (a : 0 ≤ t) (b : t ≤ B) :
    separationCost t ≤ separationCost B := by
  have y := pow_le_pow_left₀ a b 2
  have h := Real.log_nonneg (show 1 ≤ 1+65536*t^2 by linarith [sq_nonneg t])
  exact mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num))
    (add_le_add_left (Real.log_le_log (by positivity) (by linarith only [y])) _)
    (by positivity) (by positivity)

public lemma price_log (w : 0 < A) (y : 1 ≤ 1024*C^2 * r)
    (v : r ≤ A^2 + (256*A^2*C)^2) :
    |Real.log (A^2/r)| ≤ Real.log (1+65536*(A*C)^2) := by
  have d : 0 < r := pos_of_mul_pos_right (one_pos.trans_le y) (by positivity)
  rw [abs_le]
  constructor
  · rw [neg_le,← Real.log_inv,inv_div]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith only [v]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ d]
  linarith only [d,sq_nonneg A,mul_le_mul_of_nonneg_left y (sq_nonneg A)]

public theorem FirstHit.return_gap (h : FirstHit c n) (v : NoShort c n) (p : 0 < R)
    (s : Schottky.clear c R n) (l : j < n) (q : 2*(j+1) ≠ n+1) :
    R * ‖centerDerivative c n‖ ≤ separationCost (‖critical j c‖ * ‖dyn c n‖) := by
  obtain ⟨i,m,b,y⟩ := h.companion v l q
  have d : critical (i+1) c ≠ critical (j+1) c := by
    intro e
    norm_num [e] at y
  apply (h.two_marks p s l m d).trans
  have a := dist_triangle (critical (j+1) c) c (critical (i+1) c)
  rw [dist_comm _ c,return_offset,return_offset] at a
  have f := price_log (norm_pos_iff.mpr (h.earlier j l)) y
    (a.trans (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) b 2) _))
  exact mul_le_mul_of_nonneg_left (add_le_add_left f _) (by positivity)

public theorem center_return_gap (H : ↑components) (p : 0 < R)
    (s : Schottky.clear (central H).val R (period H-1)) (l : j < period H-1)
    (q : 2*(j+1) ≠ period H) :
    R * jac H ≤ separationCost (‖critical j (central H)‖ * ‖dyn (central H) (period H-1)‖) :=
  (central_hit H).return_gap (before H (Dirichlet.center_in H)) p s l
    (by rwa [Nat.sub_add_cancel (period_pos H)])

end
end MandelbrotArea.Periods.Renorm.Visits
