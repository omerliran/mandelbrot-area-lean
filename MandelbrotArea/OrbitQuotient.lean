module

public import MandelbrotArea.MultiplierArea
public import MandelbrotArea.PreSchwarzian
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
# Divided differences of the orbit and its dynamical derivative

These polynomials also work at coincident arguments. All the identities
here concern the original quadratic family.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

@[expose] public def tangent (c x y : ℂ) : ℕ → ℂ
  | 0 => 0
  | m+1 => 2 * (secant c x y m * (orbit c x m).2 + (orbit c y m).1 * tangent c x y m)

public theorem secant_id (c x y : ℂ) (n : ℕ) :
    (orbit c x n).1 - (orbit c y n).1 = secant c x y n * (x-y) := by
  induction n with
  | zero => simp [orbit,secant]
  | succ m ih =>
    rw [orbit,orbit,secant,mul_assoc _ _ (x-y),← ih]
    dsimp [quad]
    ring

public theorem tangent_id (c x y : ℂ) (n : ℕ) :
    (orbit c x n).2 - (orbit c y n).2 = tangent c x y n * (x-y) := by
  induction n with
  | zero => simp [orbit,tangent]
  | succ m ih =>
    rw [orbit,orbit,tangent,mul_assoc _ _ (x-y),add_mul,mul_assoc (orbit c y m).1,← ih,
      mul_right_comm (secant c x y m),← secant_id]
    dsimp
    ring

public lemma position (hg : AnalyticAt ℂ g z) (hu : AnalyticAt ℂ u z) (n : ℕ) :
    AnalyticAt ℂ (fun w ↦ (orbit (g w) (u w) n).1) z ∧
    AnalyticAt ℂ (fun w ↦ (orbit (g w) (u w) n).2) z := by
  induction n with
  | zero => exact ⟨hu,analyticAt_const⟩
  | succ m ih => exact ⟨(ih.1.pow 2).add hg,(analyticAt_const.mul ih.1).mul ih.2⟩

public lemma quotients (hg : AnalyticAt ℂ g z) (hu : AnalyticAt ℂ u z)
    (hv : AnalyticAt ℂ v z) (n : ℕ) :
    AnalyticAt ℂ (fun w ↦ secant (g w) (u w) (v w) n) z ∧
    AnalyticAt ℂ (fun w ↦ tangent (g w) (u w) (v w) n) z := by
  induction n with
  | zero => exact ⟨analyticAt_const,analyticAt_const⟩
  | succ m ih =>
    have a := position hg hu m
    have y := position hg hv m
    exact ⟨(a.1.add y.1).mul ih.1,analyticAt_const.mul ((ih.1.mul a.2).add (y.1.mul ih.2))⟩

@[expose] public def H (n : ℕ) (c : ℂ) := critical n c * dyn c n
@[expose] public def J (n : ℕ) (c : ℂ) := 2 * H n c

public lemma regular (n : ℕ) (c : ℂ) : AnalyticAt ℂ (H n) c :=
  ((critical_entire n).analyticAt _).mul (position analyticAt_id analyticAt_id n).2

public lemma analytic (n : ℕ) (c : ℂ) : AnalyticAt ℂ (J n) c :=
  analyticAt_const.mul (regular n c)

public theorem first (e : critical n a = 0) : deriv (J n) a = centerDerivative a n := by
  have v := (position (u:=id) (g:=id) (z:=a) analyticAt_id analyticAt_id n).2
  have t := (((critical_entire n a).hasDerivAt.fun_mul
    v.differentiableAt.hasDerivAt).const_mul 2).deriv
  refine t.trans ?_
  simp [centerDerivative,e,dyn,mul_comm,mul_left_comm]

end
end MandelbrotArea.Periods.ReturnJet
