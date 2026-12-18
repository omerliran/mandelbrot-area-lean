module

public import MandelbrotArea.CenterSeparation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparing critical and precritical heights

The defect is exactly a square of the displacement times a polynomial.
Its coefficient on the diagonal is three halves of the product of the
first two dynamical derivatives.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

@[expose] public def changeSec (c x y : ℂ) : ℕ → ℂ
  | 0 => 0
  | m+1 => (secant c x y m)^2 + 2 * (orbit c y m).1 * changeSec c x y m

public theorem change_id (c x y : ℂ) (n : ℕ) :
    secant c x y n - (orbit c y n).2 = changeSec c x y n * (x-y) := by
  induction n with
  | zero => simp [changeSec,orbit,secant]
  | succ m ih =>
    simp only [changeSec,secant,orbit]
    linear_combination secant c x y m * (secant_id c x y m) + 2 * (orbit c y m).1 * ih

public lemma diagonal (c x : ℂ) (n : ℕ) : 2*changeSec c x x n = tangent c x x n := by
  induction n with
  | zero => simp [changeSec,tangent]
  | succ m ih =>
    rw [changeSec,tangent,secant_diag,← ih]
    ring

public lemma change_analytic (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ u z)
    (d : AnalyticAt ℂ v z) (n : ℕ) :
    AnalyticAt ℂ (fun w ↦ changeSec (f w) (u w) (v w) n) z := by
  induction n with
  | zero => exact analyticAt_const
  | succ m ih =>
    exact ((quotients a b d m).1.pow 2).add ((analyticAt_const.mul (position a d m).1).mul ih)

public lemma dynamic_second (c x : ℂ) (n : ℕ) :
    deriv (deriv ((quad c)^[n])) x = tangent c x x n := by
  have e : deriv ((quad c)^[n]) =
      fun z ↦ (orbit c x n).2 + tangent c z x n * (z-x) := by
    funext z
    rw [(state _ _ _).2.deriv,← tangent_id]
    ring
  have t := (quotients (g:=fun _ ↦ c) (u:=id) (v:=fun _ ↦ x) (z:=x)
    analyticAt_const analyticAt_id analyticAt_const n).2
  rw [e]
  simpa using ((t.differentiableAt.hasDerivAt.fun_mul
    ((hasDerivAt_id' x).sub_const x)).const_add (orbit c x n).2).deriv

@[expose] public def defectFactor (n : ℕ) (c y : ℂ) :=
  changeSec c c y n * dyn c n + tangent c c y n * (orbit c y n).2

public lemma defectFactor_at (n : ℕ) (a : ℂ) :
    2 * defectFactor n a a = 3 * deriv (deriv ((quad a)^[n])) a * dyn a n := by
  rw [defectFactor,dynamic_second,← diagonal,dyn]
  ring

public lemma defectFactor_analytic (h : AnalyticAt ℂ g a) (n : ℕ) :
    AnalyticAt ℂ (fun c ↦ defectFactor n c (g c)) a :=
  ((change_analytic analyticAt_id analyticAt_id h n).mul
    (position analyticAt_id analyticAt_id n).2).add
    ((quotients analyticAt_id analyticAt_id h n).2.mul (position analyticAt_id h n).2)

@[expose] public def K (n : ℕ) (g : ℂ → ℂ) (c : ℂ) :=
  (c-g c) * (orbit c (g c) n).2^2

public lemma K_analytic (h : AnalyticAt ℂ g a) (n : ℕ) : AnalyticAt ℂ (K n g) a :=
  (analyticAt_id.sub h).mul ((position analyticAt_id h n).2.pow 2)

public theorem difference (e : (quad a)^[n] (g a) = 0) :
    H n a - K n g a = (a-g a)^2 * defectFactor n a (g a) := by
  have s := secant_id a a (g a) n
  rw [(state _ _ _).1,← critical_eq,(state _ _ _).1,e,sub_zero] at s
  rw [H,K,s,defectFactor,dyn]
  linear_combination (a-g a)*(orbit a a n).2*(change_id a a (g a) n) +
    (a-g a)*(orbit a (g a) n).2*(tangent_id a a (g a) n)

end
end MandelbrotArea.Periods.ReturnJet
