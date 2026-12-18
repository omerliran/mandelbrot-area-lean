module

public import MandelbrotArea.CubicIsolation
public import MandelbrotArea.CenterClearance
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
# The center derivative as a regular divided difference

For an isolated center the divided difference stays away from zero
on the full comparison disk, with a polynomial modulus bound.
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

@[expose] public def atPeriod (H : ↑components) (x : ℂ) :=
  dyn x (period H)

@[expose] public def quotient (H : ↑components) :=
  dslope (atPeriod H) (central H).val

public lemma atPeriod_zero (H : ↑components) : atPeriod H (central H) = 0 := by
  let n := period H-1
  have v : period H = n+1 := (Nat.sub_add_cancel (period_pos H)).symm
  rw [atPeriod,v,dyn_succ,show critical n (central H) = 0 from (central_hit H).hit]
  ring

public lemma quotient_center (H : ↑components) : ‖quotient H (central H)‖ = jac H := by
  rw [quotient,dslope_same]
  let n := period H-1
  have v : period H = n+1 := (Nat.sub_add_cancel (period_pos H)).symm
  have e : atPeriod H = fun z ↦ dyn z (n+1) := by unfold atPeriod; rw [v]
  rw [e,next_change,show critical n (central H) = 0 from (central_hit H).hit,
    zero_mul,add_zero,mul_comm (deriv _ _),← mul_assoc]
  rfl

public lemma quotient_modulus (H : ↑components) (x : ℂ) :
    dist x (central H).val * ‖quotient H x‖ = ‖dyn x (period H)‖ := by
  have t := congrArg norm (sub_smul_dslope (atPeriod H) (central H).val x)
  rw [smul_eq_mul,norm_mul,← dist_eq_norm,atPeriod_zero,sub_zero] at t
  exact t

public theorem Alone.quotient_bound (l : Alone c H R) (s : c ∉ attracting)
    (d : dist c (central H).val < R) (h : x ∈ ball c R) :
    1 ≤ 16 * R * ((period H:ℝ)+1)^3 * ‖quotient H x‖ := by
  by_cases e : x = (central H).val
  · subst x
    rw [quotient_center]
    have p := jac_pos H
    have k : c ∉ ball (central H).val (1/(4*jac H)) :=
      fun m ↦ outside_component s H ((center_estimate H).1 m)
    rw [mem_ball,not_lt,div_le_iff₀ (by positivity)] at k
    refine le_trans k ?_
    have w : 1 ≤ ((period H:ℝ)+1)^3 := one_le_pow₀ (by simp)
    have r := (center_dist_pos s H).trans d
    apply (show dist c (central H).val * (4*jac H) ≤ 16 * R * 1 * jac H by
      linarith [mul_le_mul_of_nonneg_right d.le p.le,mul_pos r p]).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (by positivity)) p.le
  have t := l.bound s d h
  rw [← quotient_modulus] at t
  apply le_of_mul_le_mul_left _ (dist_pos.mpr e)
  linarith only [t]

end
end MandelbrotArea.Periods.Renorm.Visits
