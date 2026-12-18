module

public import MandelbrotArea.OrbitFactors
public import MandelbrotArea.Expansion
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An extra zero of the orbit difference on each circuit

Here the small parameter w is the multiplier. After k full circuits the
orbit beginning at zero agrees with the marked cycle modulo w^(k+1).
The first step of the next circuit gains another power.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


variable (b : Branch a n 1)

public lemma periodic (t : w ∈ ball (0:ℂ) 1) :
    point (b.g w) (b.p w) (n+1) = b.p w ∧ mulAt (b.g w) (b.p w) (n+1) = w := by
  have x := b.equation w t
  exact ⟨(state _ _ _).1.symm.trans (sub_eq_zero.mp (congrArg Prod.fst x)),
    congrArg Prod.snd x⟩

private lemma extra (k l : ℕ)
    (v₀ : Vanishes (k+1) fun w ↦ point (b.g w) 0 ((n+1)*k) - b.p w) :
    Vanishes (k+2) fun w ↦
      critical ((n+1)*k+l) (b.g w) - point (b.g w) (b.p w) (l+1) := by
  have h := b.analytic 0 (mem_ball_self b.pos)
  have f := b.cycle 0 (mem_ball_self b.pos)
  let F := fun w ↦ point (b.g w) 0 ((n+1)*k)
  have y : AnalyticAt ℂ F 0 := (along h (f:=fun _ ↦ 0) analyticAt_const _).1
  have v : F 0 = 0 := by
    have t := (periodic b (mem_ball_self b.pos)).1
    rw [b.marked] at t
    exact (IsPeriodicPt.mul_const (show IsPeriodicPt (quad (b.g 0)) (n+1) 0 from t) k).eq
  have u := first_factor (y.fun_add f) (by rw [v,b.marked,add_zero])
  have t : Vanishes (k+2) (fun w ↦ quad (b.g w) (F w) - quad (b.g w) (b.p w)) :=
    (v₀.mul u).of_eventuallyEq (Eventually.of_forall fun w ↦ by unfold F quad; ring)
  apply (segment h ((y.fun_pow 2).fun_add h) ((f.fun_pow 2).fun_add h) t l).1.of_eventuallyEq
  refine Eventually.of_forall fun w ↦ ?_
  change _ - _ = point _ (quad _ (F w)) _ - point _ (quad _ (b.p w)) _
  unfold F point
  rw [← iterate_succ_apply,← iterate_succ_apply,← iterate_add_apply,← zero_start,
      show l+1+(n+1)*k = (n+1)*k+l+1 by omega]

public lemma cycle_factor (k : ℕ) :
    Vanishes (k+1) fun w ↦ point (b.g w) 0 ((n+1)*k) - b.p w := by
  induction k with
  | zero =>
    rw [mul_zero]
    have f := b.cycle 0 (mem_ball_self b.pos)
    exact first_factor (analyticAt_const.fun_sub f) (by simp [point,b.marked])
  | succ k ih =>
    apply (extra b k n ih).of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℂ) b.pos] with w m
    rw [(periodic b m).1,← zero_start,Nat.mul_succ,← Nat.add_assoc]
    rfl

public lemma advanced (k l : ℕ) :
    Vanishes (k+2) fun w ↦
      critical ((n+1)*k+l) (b.g w) - point (b.g w) (b.p w) (l+1) :=
  extra b k l (cycle_factor b k)

end
end MandelbrotArea.Periods.Susceptibility
