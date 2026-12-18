module

public import MandelbrotArea.ShapeReal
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
Explicit growth of the multiplier derivative on expanding critical orbits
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

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def Expands (a : ℂ) (n : ℕ) := ∀ i < n, 5/4 ≤ ‖critical i a‖

public lemma real_expands (n : ℕ) :
    ∃ a ∈ Ico (-2:ℝ) (-5/3), critical (n+2) (a:ℂ) = 0 ∧ Expands a (n+2) := by
  obtain ⟨a,t,v,w⟩ := RealBranch.positive_branch n
  refine ⟨a,t,by rw [← RealBranch.real,v,Complex.ofReal_zero],?_⟩
  intro j h
  have g := w (j+1) ⟨Nat.succ_pos _,h⟩
  rw [RealBranch.succ] at g
  rw [← RealBranch.real,Complex.norm_real,Real.norm_eq_abs]
  nlinarith only [g,sq_abs (RealBranch.orbit j a),abs_nonneg (RealBranch.orbit j a),t.2]

public lemma Expands.first (v : Expands a n) (h : critical n a = 0) : FirstHit a n :=
  ⟨h,fun i l ↦ norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (v i l))⟩

public lemma Expands.derivatives (v : Expands a n) :
    (5/2)^n ≤ ‖dyn a n‖ ∧ (5/2)^n + 2 ≤ 3*‖deriv (critical n) a‖ := by
  induction n with
  | zero => simp [dyn,orbit,critical]; norm_num
  | succ n ih =>
    obtain ⟨b,c⟩ := ih (fun i l ↦ v i (Nat.lt_succ_of_lt l))
    have k : 5/2 ≤ ‖2*critical n a‖ := by
      rw [norm_mul,Complex.norm_two]
      linarith only [v n (Nat.lt_succ_self _)]
    rw [dyn_succ,norm_mul,param_succ,pow_succ']
    refine ⟨mul_le_mul k b (by positivity) (norm_nonneg _),?_⟩
    have d := mul_le_mul_of_nonneg_right k (norm_nonneg (deriv (critical n) a))
    have e := norm_sub_norm_le (2*critical n a*deriv (critical n) a) (-1)
    rw [norm_mul,norm_neg,norm_one,sub_neg_eq_add] at e
    linarith only [c,d,e]

public theorem jac_lower (v : Expands (central H).val (period H-1)) :
    2/3*(25/4)^(period H-1) ≤ jac H := by
  obtain ⟨l,r⟩ := v.derivatives
  let n := period H-1
  rw [jac,centerDerivative,norm_mul,norm_mul,Complex.norm_two,
    show (25/4:ℝ) = (5/2)*(5/2) by norm_num,mul_pow]
  have a := mul_le_mul l (show (5/2)^n ≤ 3*‖deriv (critical n) (central H)‖ by
    unfold n; linarith only [r]) (by positivity) (norm_nonneg _)
  unfold n at a
  linarith only [a]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
