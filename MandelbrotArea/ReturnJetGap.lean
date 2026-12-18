module

public import MandelbrotArea.SecondPass
public import MandelbrotArea.DoubleDifference
public import MandelbrotArea.RepeatQuotient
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
The first nonzero term of the difference of two normalized returns

Factoring out the square of the critical return avoids second-order
chain rules at moving arguments.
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

open ReturnJet ReturnRatio

@[expose] public def deviation (n : ℕ) (x : ℂ) (w : ℂ) :=
  changeSec x (quad x (critical n x*w)) x n

public lemma dev_analytic (h : AnalyticAt ℂ f a) (n : ℕ) :
    AnalyticAt ℂ (fun t ↦ deviation n t (f t)) a :=
  change_analytic analyticAt_id ((((critical_entire n).analyticAt a).mul h).pow 2 |>.add
    analyticAt_id) analyticAt_id n

public lemma dev_eq (n : ℕ) (x w : ℂ) :
    ReturnRatio.sec n x (critical n x*w) - dyn x n = deviation n x w*(critical n x*w)^2 := by
  have j := change_id x (quad x (critical n x*w)) x n
  rw [quad,add_sub_cancel_right] at j
  exact j

@[expose] public def gapTerm (n : ℕ) (x : ℂ) :=
  (ratio n 1 x+1) * ReturnRatio.sec n x (critical n x) *
    ReturnRatio.sec n x (critical n x*ratio n 1 x) +
    critical n x * ((ratio n 1 x)^2*deviation n x (ratio n 1 x) - deviation n x 1)

public lemma gap_analytic (n : ℕ) (x : ℂ) : AnalyticAt ℂ (gapTerm n) x := by
  have v := (critical_entire n).analyticAt x
  have u := ReturnRatio.analytic n 1 x
  exact (((u.add analyticAt_const).mul (sec_analytic v n)).mul
    (sec_analytic (v.mul u) n)).add
    (v.mul (((u.pow 2).mul (dev_analytic u n)).sub (dev_analytic analyticAt_const n)))

public lemma gap_identity (n : ℕ) (x : ℂ) :
    ratio n 2 x - ratio n 1 x = critical n x ^ 2 * gapTerm n x := by
  have t : ratio n 1 x = 1+critical n x*ReturnRatio.sec n x (critical n x) := by
    simp [ratio]
  have b := dev_eq n x 1
  rw [mul_one] at b
  have u : ratio n 2 x = 1 + critical n x * ratio n 1 x ^ 2 *
      ReturnRatio.sec n x (critical n x*ratio n 1 x) := rfl
  rw [u,gapTerm]
  linear_combination
    (critical n x * (ratio n 1 x+1) * ReturnRatio.sec n x (critical n x*ratio n 1 x)-1) * t +
    critical n x * (dev_eq n x (ratio n 1 x)) - critical n x * b

public lemma gap_at (z : critical n a = 0) : gapTerm n a = 2 * dyn a n ^ 2 := by
  rw [gapTerm,at_zero z,z]
  simp only [zero_mul,add_zero,ReturnRatio.sec,quad,zero_pow (by decide : 2 ≠ 0),zero_add,
    secant_diag,dyn]
  ring

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
