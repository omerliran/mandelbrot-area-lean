module

public import MandelbrotArea.JetRatio
public import MandelbrotArea.LandauScale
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
Successive passes through a moving target

A zero on the (k+1)-st pass forces a center in period (k+2)p
whose period does not divide p.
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

open ReturnRatio Schottky

@[expose] public def pass (n : ℕ) (g : ℂ → ℂ) (k : ℕ) (x : ℂ) :=
  1+(second n g x-1)*ratio n k x ^ 2

public lemma pass_analytic (u : Pull b R n g) (t : x ∈ ball b R) (k : ℕ) :
    AnalyticAt ℂ (pass n g k) x :=
  analyticAt_const.add (((second_analytic u t).sub analyticAt_const).mul
    ((ReturnRatio.analytic n k x).pow 2))

public lemma pass_one (z : critical n a = 0) (g : ℂ → ℂ) (k : ℕ) : pass n g k a = 1 := by
  simp [pass,second,z]

public lemma pass_slope (u : Pull b R n g) (v : a ∈ ball b R) (e : g a = a)
    (z : critical n a = 0) (k : ℕ) :
    2*deriv (pass n g k) a = centerDerivative a n := by
  have b := ((second_analytic u v).differentiableAt.hasDerivAt.sub_const 1).fun_mul
    ((ReturnRatio.analytic n k a).differentiableAt.hasDerivAt.fun_pow 2)
  unfold pass
  rw [(b.const_add 1).deriv,(second_hit u v).mpr z,at_zero z,sub_self,
    zero_mul,one_pow,mul_one,add_zero,second_slope u v e z]

public lemma pass_zero (u : Pull b R n g) (v : x ∈ ball b R)
    (z : pass n g k x = 0) :
    (quad x)^[(n+1)*(k+2)] 0 = 0 ∧ critical n x ≠ 0 := by
  have j : (quad x)^[(n+1)*(k+1)] 0 = critical n x * ratio n k x := multiple n k x
  have t := second_factor u v
  rw [critical] at t
  have m : quad x (critical n x * ratio n k x) = g x := by
    rw [pass] at z
    unfold quad
    apply sub_eq_zero.mp
    linear_combination (x-g x)*z - ratio n k x ^ 2*t
  refine ⟨?_,fun e ↦ one_ne_zero ((pass_one e g k).symm.trans z)⟩
  rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,j,iterate_succ_apply,m,u.ends _ v]

@[expose] public def NoNew (b : ℂ) (R : ℝ) (n : ℕ) :=
  ∀ x ∈ ball b R, ∀ k ≤ 2, (quad x)^[(n+1)*(k+2)] 0 = 0 → critical n x = 0

public lemma NoNew.pass_ne (t : NoNew b R n) (u : Pull b R n g)
    (v : x ∈ ball b R) (k : j ≤ 2) : pass n g j x ≠ 0 :=
  fun z ↦ (pass_zero u v z).2 (t _ v j k (pass_zero u v z).1)

public lemma NoNew.ratio_ne (t : NoNew b R n) (v : x ∈ ball b R) (k : j ≤ 2) :
    ratio n (j+1) x ≠ 0 := by
  intro z
  have f := multiple n (j+1) x
  rw [z,mul_zero] at f
  exact one_ne_zero ((at_zero (t _ v _ k f) (j+1)).symm.trans z)

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
