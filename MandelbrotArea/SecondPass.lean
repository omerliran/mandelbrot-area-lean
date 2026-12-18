module

public import MandelbrotArea.LimitedDisk
public import MandelbrotArea.OrbitContact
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
A divided difference detecting a center on the second pass

Take the secant through a moving precritical point, so the value
one forces a critical return and zero forces a new return.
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

open Schottky ReturnJet

@[expose] public def second (n : ℕ) (g : ℂ → ℂ) (t : ℂ) :=
  1+critical n t*secant t t (g t) n

public lemma second_analytic (u : Pull b R n g) (v : x ∈ ball b R) :
    AnalyticAt ℂ (second n g) x :=
  analyticAt_const.add (((critical_entire n).analyticAt x).mul
    (quotients analyticAt_id analyticAt_id (u.ana x v) n).1)

public lemma second_slope (u : Pull b R n g) (v : a ∈ ball b R) (e : g a = a)
    (z : critical n a = 0) : 2*deriv (second n g) a = centerDerivative a n := by
  have s : AnalyticAt ℂ (fun t ↦ secant t t (g t) n) a :=
    (quotients analyticAt_id analyticAt_id (u.ana a v) n).1
  unfold second
  rw [(((critical_entire n a).hasDerivAt.fun_mul
    s.differentiableAt.hasDerivAt).const_add 1).deriv,e,secant_diag,z,zero_mul,
    add_zero,centerDerivative,dyn]
  ring

public lemma second_factor (u : Pull b R n g) (v : x ∈ ball b R) :
    (x-g x)*second n g x = critical (n+1) x - g x := by
  have r := secant_id x x (g x) n
  rw [(state _ _ _).1,(state _ _ _).1,u.ends _ v,sub_zero,← critical_eq] at r
  rw [second,critical]
  linear_combination -critical n x * r

public lemma second_hit (u : Pull b R n g) (v : x ∈ ball b R) :
    second n g x = 1 ↔ critical n x = 0 := by
  constructor
  · intro h
    have t := second_factor u v
    rw [h,mul_one,critical] at t
    exact sq_eq_zero_iff.mp (by linear_combination -t)
  intro h
  rw [second,h,zero_mul,add_zero]

public lemma second_zero (u : Pull b R n g) (v : x ∈ ball b R)
    (z : second n g x = 0) :
    critical (n+1+n) x = 0 ∧ critical n x ≠ 0 := by
  have t := second_factor u v
  rw [z,mul_zero] at t
  refine ⟨?_,fun h ↦ zero_ne_one (z.symm.trans ((second_hit u v).mpr h))⟩
  rw [← stage,sub_eq_zero.mp t.symm,u.ends _ v]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
