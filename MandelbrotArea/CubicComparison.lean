module

public import MandelbrotArea.CubicQuotient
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
# Locally comparing a center score to the last dynamical derivative

The required radius is logarithmic in the derivative and the period.
The proof uses the lower bound on a divided difference on the larger
disk and the exact value of this quotient at the center.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

@[expose] public def factor (b : ℝ) := 16 * (1 + Real.log b)

public lemma factor_large (a : 1 ≤ B) : 1 < factor B := by
  unfold factor
  linarith [Real.log_nonneg a]

public lemma factor_log (a : 1 ≤ B) : 2 * Real.log (factor B * B) ≤ factor B - 1 := by
  have v := one_pos.trans (factor_large a)
  have w := one_pos.trans_le a
  have k := Real.log_le_sub_one_of_pos (show 0 < factor B / 4 by positivity)
  rw [Real.log_div v.ne' (by norm_num)] at k
  rw [Real.log_mul v.ne' w.ne']
  unfold factor at *
  linarith only [k,Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num),Real.log_nonneg a]

@[expose] public def sizeFactor (c : ℂ) (n : ℕ) := 16*((n:ℝ)+1)^3*‖dyn c n‖

public lemma sizeFactor_one (s : c ∉ attracting) (n : ℕ) : 1 ≤ sizeFactor c n := by
  unfold sizeFactor
  linarith only [cubic (no_short_of_out s n)]

@[expose] public def spaced (c : ℂ) (H : ↑components) :=
  Alone c H (factor (sizeFactor c (period H)) * dist c (central H).val)

public theorem spaced.comparison (l : spaced c H) (s : c ∉ attracting) :
    dist c (central H).val * jac H ≤ Real.exp 1 * ‖dyn c (period H)‖ := by
  let b := sizeFactor c (period H)
  let d := dist c (central H).val
  let R := factor b*d
  have a : 1 ≤ b := sizeFactor_one s _
  have w : 0 < d := center_dist_pos s H
  have t : d < R := lt_mul_of_one_lt_left w (factor_large a)
  have p := w.trans t
  have h : Alone c H R := l
  have u : AnalyticOnNhd ℂ (quotient H) (ball c R) :=
    fun x _ ↦ (dyn_analytic x (period H)).dslope
  have v : 16 * R * ((period H:ℝ)+1)^3 * ‖quotient H c‖ = factor b * b := by
    conv => rhs; arg 2; unfold b sizeFactor; rw [← quotient_modulus H c]
    unfold R d
    ring
  have f := compare_modulus (z:=(central H).val) p (by positivity :
    0 < 16 * R * ((period H:ℝ)+1)^3)
    (one_lt_mul_of_lt_of_le (factor_large a) a) u
    (fun _ m ↦ h.quotient_bound s t m) v.le
    (by rw [mem_ball,dist_comm]; exact t) (by
      change 2 * Real.log (factor b*b) * d ≤ factor b*d-d
      linarith only [mul_le_mul_of_nonneg_right (factor_log a) w.le])
  rw [quotient_center] at f
  rw [← quotient_modulus]
  exact (mul_le_mul_of_nonneg_left f dist_nonneg).trans_eq (by ring)

public theorem spaced.score (l : spaced c H) (s : c ∉ attracting) :
    Periods.score c H ≤ (Real.exp 1 * ‖dyn c (period H)‖)^2 :=
  pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) (l.comparison s) _

end
end MandelbrotArea.Periods.Renorm.Visits
