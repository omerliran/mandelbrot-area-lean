module

public import MandelbrotArea.FoldDuration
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
# A uniform distance ratio growing sublinearly in the period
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

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Preimages

public lemma time_window (n : ℕ) :
    ∃ m : ℕ, n ≤ (m+1)*4^m ∧ (4:ℝ)^m * Real.log ((n:ℝ)+2) ≤ 56*((n:ℝ)+1) := by
  have p (m : ℕ) : m+1 ≤ 2^m := by
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ]; omega
  have h : ∃ m : ℕ, n ≤ (m+1)*4^m := ⟨n,(Nat.le_succ n).trans
    (Nat.le_mul_of_pos_right _ (by positivity))⟩
  obtain ⟨m,l,u⟩ := Nat.findX h
  refine ⟨m,l,?_⟩
  have b : n+2 ≤ 8^(m+1) := by
    have d := l.trans (Nat.mul_le_mul_right (4^m) (p m))
    rw [← mul_pow,show 2*4=8 by decide] at d
    rw [pow_succ]
    have : 0 < 8^m := by positivity
    omega
  have d := Real.log_le_log (by positivity : (0:ℝ)<n+2)
    (show (n:ℝ)+2 ≤ 8^(m+1) by exact_mod_cast b)
  rw [Real.log_pow] at d
  have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have y : (4:ℝ)^m * (m+1) ≤ 8*(n+1) := by
    cases m with
    | zero => simp only [pow_zero,Nat.cast_zero]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    | succ j =>
      have t : (j+1)*4^j < n := lt_of_not_ge (u j (Nat.lt_succ_self j))
      have v : ((j:ℝ)+1)*4^j < n := by exact_mod_cast t
      rw [pow_succ,Nat.cast_succ]
      linarith only [v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (show (0:ℝ)≤4^j by positivity)]
  have s := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (m+1))
  rw [Nat.cast_succ] at s d
  linarith only [mul_le_mul_of_nonneg_left (d.trans s) (show (0:ℝ)≤4^m by positivity),y]

/-- The parameter disk only excludes centers of strictly smaller period. -/
public theorem uniform_spacing (o : 0 < R) (w : clear a R n) (u : critical n a = 0)
    (z : critical n b = 0) (e : b ≠ a) :
    R * Real.log ((n:ℝ)+2) ≤ 56*universalCost*((n:ℝ)+1)*dist b a := by
  obtain ⟨m,p,k⟩ := time_window n
  apply (mul_le_mul_of_nonneg_right (clock_spacing o w u z e p)
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))).trans
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k universal_pos.le)
    (dist_nonneg (x:=b) (y:=a))]

public theorem separation_at_center (o : 0 < R)
    (w : clear (central H).val R (period H-1))
    (z : critical (period H-1) b = 0) (e : b ≠ (central H).val) :
    R * Real.log ((period H:ℝ)+1) ≤ 56*universalCost*(period H:ℝ)*dist b (central H).val := by
  have p := uniform_spacing o w (central_hit H).hit z e
  rw [Nat.cast_sub (period_pos H),Nat.cast_one,sub_add_cancel,
    show (period H:ℝ)-1+2 = period H+1 by ring] at p
  exact p

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
