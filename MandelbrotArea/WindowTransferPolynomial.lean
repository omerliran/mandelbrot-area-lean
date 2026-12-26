module

public import MandelbrotArea.WindowTransferBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# The parameter polynomials and their derivative at a center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N K : ℕ} {D E V : Set ℂ} {x y z a c : ℂ} {L δ : ℝ} {P Q : ℂ[X]}

/-- The j-th forward image of zero as a polynomial in the parameter. -/
@[expose] public def criticalPoly : ℕ → ℂ[X]
  | 0 => 0
  | n+1 => (gleason n).map (algebraMap ℤ ℂ)

/-- The coefficient of the square term of the period m+1 return. -/
@[expose] public def scale : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => 2 * criticalPoly (n+1) * scale n

/-- The j-th critical value of the normalized return. No division at
earlier centers is needed to define these polynomials. -/
@[expose] public def mark (m j : ℕ) : ℂ[X] :=
  scale m * criticalPoly ((m+1)*j)

public lemma eval_succ (m : ℕ) (x : ℂ) :
    (criticalPoly (m+1)).eval x = critical m x := by
  rw [criticalPoly,eval_map,← aeval_def,gleason_eval]

public lemma eval_critical (n : ℕ) (x : ℂ) :
    (criticalPoly n).eval x = (quad x)^[n] 0 := by
  cases n with
  | zero => simp [criticalPoly]
  | succ n =>
    rw [eval_succ,critical_eq,iterate_succ_apply]
    simp [quad]

public lemma eval_scale (m : ℕ) (x : ℂ) :
    (scale m).eval x = dyn x m := by
  induction m with
  | zero => simp [scale,dyn,orbit]
  | succ m ih => rw [scale,eval_mul,eval_mul,eval_ofNat,eval_succ,ih,dyn_succ]

public lemma eval_mark (m j : ℕ) (x : ℂ) :
    (mark m j).eval x = dyn x m * ((quad x)^[m+1])^[j] 0 := by
  rw [mark,eval_mul,eval_scale,eval_critical,iterate_mul]

public lemma mark_zero (m : ℕ) : mark m 0 = 0 := by simp [mark,criticalPoly]

public lemma mark_one (m : ℕ) (x : ℂ) :
    (mark m 1).eval x = dyn x m * critical m x := by
  rw [mark,mul_one,eval_mul,eval_scale,eval_succ]

public lemma scale_ne (m : ℕ) : scale m ≠ 0 := by
  induction m with
  | zero => simp [scale]
  | succ m ih =>
    rw [scale,criticalPoly]
    exact mul_ne_zero (mul_ne_zero two_ne_zero ((gleason_monic m).1.map _).ne_zero) ih

public lemma mark_succ_ne (m j : ℕ) : mark m (j+1) ≠ 0 := by
  rw [mark,Nat.mul_succ,← Nat.add_assoc,criticalPoly]
  exact mul_ne_zero (scale_ne _) ((gleason_monic _).1.map _).ne_zero

public lemma mark_degree (m : ℕ) : 0 < (mark m 1).natDegree := by
  have u : (criticalPoly (m+1)).Monic := (gleason_monic m).1.map _
  rw [mark,mul_one,natDegree_mul (scale_ne m) u.ne_zero,criticalPoly,
    (gleason_monic m).1.natDegree_map,(gleason_monic m).2]
  positivity

public lemma Marked.zero (h : Marked m x) :
    (mark m 1).eval x = 0 ↔ critical m x = 0 := by
  rw [mark_one,mul_eq_zero,or_iff_right (dyn_before_return h.1)]

public lemma mark_deriv (h : critical m x = 0) :
    2 * deriv (fun z => (mark m 1).eval z) x = centerDerivative x m := by
  have t : Differentiable ℂ (fun y => dyn y m) := by
    simpa only [eval_scale] using (scale m).differentiable
  simp only [mark_one,deriv_fun_mul (t x) (critical_entire m x),h,centerDerivative]
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
