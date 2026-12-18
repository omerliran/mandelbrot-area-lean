module

public import MandelbrotArea.CubicCoverage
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
# Leading coefficients at a repeated center zero

Advance the critical orbit for full circuits, dividing by one more
parameter factor on the last step of each circuit. Both value and
parameter derivative of the orbit repeat after the first return.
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

public lemma centered_periodic (H : ↑components) (i : ℕ) :
    critical (period H+i) (central H) = critical i (central H) ∧
    deriv (critical (period H+i)) (central H) = deriv (critical i) (central H) := by
  let a := (central H).val
  let n := period H-1
  have e : period H = n+1 := (Nat.sub_add_cancel (period_pos H)).symm
  have v : critical n a = 0 := (central_hit H).hit
  change critical (period H+i) a = critical i a ∧
    deriv (critical (period H+i)) a = deriv (critical i) a
  induction i with
  | zero =>
    rw [Nat.add_zero,e,param_succ,v]
    simp [critical,v]
  | succ i ih =>
    rw [← Nat.add_assoc,param_succ,param_succ,ih.1,ih.2]
    exact ⟨congrArg (fun z : ℂ ↦ z^2+a) ih.1,rfl⟩

public lemma centered_repeat (H : ↑components) (k i : ℕ) :
    critical (period H*k+i) (central H) = critical i (central H) ∧
    deriv (critical (period H*k+i)) (central H) = deriv (critical i) (central H) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm _ (period H),add_assoc,
      (centered_periodic H _).1,(centered_periodic H _).2]
    exact ih

public lemma advance_cycles (H : ↑components) (k i : ℕ)
    (v : ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, dyn x (period H*k) = (x-(central H).val)^k * g x) ∧
      ‖g (central H)‖ = jac H ^ k) :
    ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, dyn x (period H*k+i) = (x-(central H).val)^k * g x) ∧
      ‖g (central H)‖ = jac H ^ k * ‖dyn (central H) i‖ := by
  induction i with
  | zero =>
    simpa only [Nat.add_zero,show dyn (central H) 0 = 1 from rfl,norm_one,mul_one] using v
  | succ i ih =>
    obtain ⟨g,u,e,a⟩ := ih
    refine ⟨fun x ↦ 2*critical (period H*k+i) x * g x,
      fun x ↦ (analyticAt_const.mul ((critical_entire _).analyticAt _)).mul (u _),?_,?_⟩
    · intro x
      rw [← Nat.add_assoc,dyn_succ,e]
      ring
    dsimp only
    rw [(centered_repeat H _ _).1,dyn_succ,norm_mul,norm_mul _ (dyn _ _),a]
    ring

public lemma full_cycles (H : ↑components) (k : ℕ) :
    ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, dyn x (period H*k) = (x-(central H).val)^k * g x) ∧
      ‖g (central H)‖ = jac H ^ k := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ 1,fun _ ↦ analyticAt_const,fun x ↦ by simp [dyn,orbit],by simp⟩
  | succ k ih =>
    let i := period H-1
    let j := period H*k+i
    let a := (central H).val
    obtain ⟨g,u,e,d⟩ := advance_cycles H k i ih
    have o : critical j a = 0 := (centered_repeat H k i).1.trans (central_hit H).hit
    have r : period H*(k+1) = j+1 := by
      rw [Nat.mul_succ]
      exact congrArg (period H*k+·) (Nat.sub_add_cancel (period_pos H)).symm |>.trans
        (Nat.add_assoc _ i 1).symm
    refine ⟨fun x ↦ 2*dslope (critical j) a x * g x,fun x ↦
      (analyticAt_const.mul ((critical_entire j).analyticAt x).dslope).mul (u x),?_,?_⟩
    · intro x
      have h := sub_smul_dslope (critical j) a x
      rw [smul_eq_mul,o,sub_zero] at h
      rw [r,dyn_succ,show dyn x j = _ from e x,← h]
      unfold a
      ring
    change ‖2 * dslope (critical (period H*k+i)) a a * g a‖ = _
    rw [dslope_same,(centered_repeat H k i).2,norm_mul,norm_mul,show ‖g a‖ = _ from d,pow_succ]
    have y : jac H = ‖(2:ℂ)‖ * ‖dyn a i‖ * ‖deriv (critical i) a‖ := by
      rw [jac,centerDerivative,norm_mul,norm_mul]
    rw [y]
    unfold a
    ring

public theorem remove_cycles (H : ↑components) (n : ℕ) :
    ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, dyn x n = (x-(central H).val)^(n/period H) * g x) ∧
      ‖g (central H)‖ = jac H ^ (n/period H) * ‖dyn (central H) (n%period H)‖ := by
  have v := advance_cycles H (n/period H) (n%period H) (full_cycles H _)
  rwa [Nat.div_add_mod] at v

end
end MandelbrotArea.Periods.Renorm.Visits
