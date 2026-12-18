module

public import MandelbrotArea.OrbitBlaschke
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
# Contact with a critical zero and a bound on the orbit derivative

A zero at any divisor of the tested period gives a component of
controlled score. There is no dependence on how many other zeros
are nearby.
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

namespace LocalSize
open scoped ComplexConjugate
variable {a b : ℂ} {δ : ℝ}


public lemma hit (h : critical n a = 0) :
    ∃ H : ↑components, (central H).val = a ∧ period H ∣ n+1 := by
  let b : ↑centers := ⟨a,n,h⟩
  have v : IsPeriodicPt (quad b.val) (n+1) 0 := (zero_start _ _).trans h
  have u := isPeriodicPt_iff_minimalPeriod_dvd.mp v
  rw [CenterCount.center_period,index,Nat.sub_add_cancel (period_pos _)] at u
  exact ⟨componentOf b,congrArg Subtype.val (center_bijection.1 (central_spec _)),u⟩

public theorem multiple_bound (p : 0 < n) (j : period H ∣ n)
    (v : (central H).val ∈ ball c R) (b : 0 ≤ B)
    (u : ∀ z ∈ sphere c R, ‖dyn z n‖ ≤ B^(n/period H)) :
    (R^2-dist c (central H).val ^ 2)*jac H ≤ R*B := by
  have d := dist_nonneg.trans_lt (mem_ball.mp v)
  have w := Nat.div_pos (Nat.le_of_dvd p j) (period_pos H)
  have h := orbit_bound v u
  rw [Nat.mod_eq_zero_of_dvd j,show dyn (central H) 0 = 1 from rfl,
    norm_one,mul_one,← mul_pow] at h
  exact le_of_pow_le_pow_left₀ w.ne' (by positivity) h

public theorem contact (p : 0 < R) (b : 1 ≤ B) (l : 0 < L)
    (u : ∀ z ∈ sphere c R, ‖dyn z (n+1)‖ ≤ B)
    (v : a ∈ ball c R) (h : critical n a = 0)
    (q : dist c a * R ≤ L * (R^2 - dist c a ^ 2)) :
    ∃ H : ↑components, (central H).val = a ∧ period H ∣ n+1 ∧
      dist c (central H).val * jac H ≤ L * B := by
  obtain ⟨H,rfl,j⟩ := hit h
  have k := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) j) (period_pos H)
  have w := pow_le_pow_right₀ b (show 1 ≤ (n+1)/period H from k)
  rw [pow_one] at w
  have e := multiple_bound (Nat.succ_pos _) j v (zero_le_one.trans b) (fun z t ↦ (u z t).trans w)
  refine ⟨H,rfl,j,le_of_mul_le_mul_left ?_ p⟩
  linarith only [mul_le_mul_of_nonneg_right q (jac_pos H).le,mul_le_mul_of_nonneg_left e l.le]

public theorem half (p : 0 < R) (b : 1 ≤ B) (u : ∀ z ∈ sphere c R, ‖dyn z (n+1)‖ ≤ B)
    (v : a ∈ closedBall c (R/2)) (h : critical n a = 0) :
    ∃ H : ↑components, (central H).val = a ∧ period H ∣ n+1 ∧
      dist c (central H).val * jac H ≤ (2/3) * B := by
  have y := mem_closedBall.mp v
  rw [dist_comm] at y
  exact contact p b (by norm_num : (0:ℝ) < 2/3) u
    (mem_ball.mpr (by rw [dist_comm]; linarith)) h
    (by linarith only [pow_le_pow_left₀ dist_nonneg y 2,mul_le_mul_of_nonneg_right y p.le])

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
