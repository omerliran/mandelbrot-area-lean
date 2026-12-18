module

public import MandelbrotArea.CycleFactors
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
# Removing the singular factor from the inverse derivative series
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


variable (b : Branch a n 1)

@[expose] public def block (i : ℕ) (w : ℂ) :=
  mulAt (b.g w) (critical i (b.g w)) (n+1)

public lemma block_eq (i : ℕ) (w : ℂ) :
    dyn (b.g w) (i+(n+1)) = dyn (b.g w) i * block b i w := by
  rw [Nat.add_comm,block,critical_eq,mul_comm]
  exact NeutralCycle.weight_add _ _ _ _

public lemma block_factor (k l : ℕ) :
    Vanishes (k+2) fun w ↦ block b ((n+1)*k+l) w - w := by
  have h := b.analytic 0 (mem_ball_self b.pos)
  have f := b.cycle 0 (mem_ball_self b.pos)
  have t := advanced b k l
  have v := (critical_entire ((n+1)*k+l)).analyticAt (b.g 0) |>.comp h
  have e := (segment h v (along h f (l+1)).1 t (n+1)).2
  apply e.of_eventuallyEq
  filter_upwards [ball_mem_nhds (0:ℂ) b.pos] with w m
  obtain ⟨d,r⟩ := periodic b m
  rw [NeutralCycle.weight_turn (Nat.succ_pos _) d (l+1),r]
  rfl

variable (s : ∀ i < n, critical i a ≠ 0)

include s in
public lemma initial_unit (d : l ≤ n) :
    HasOrder 0 fun w ↦ dyn (b.g w) l := by
  have h := b.analytic 0 (mem_ball_self b.pos)
  apply at_origin (along h h l).2
  rw [b.center]
  change dyn a l ≠ 0
  induction l with
  | zero => exact one_ne_zero
  | succ j ih =>
    rw [dyn_succ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (s _ d)) (ih (by omega))

include s in
public lemma order (k : ℕ) (d : l ≤ n) :
    HasOrder k fun w ↦ dyn (b.g w) ((n+1)*k+l) := by
  induction k with
  | zero => simpa using initial_unit b s d
  | succ k ih =>
    apply (ih.mul (block_factor b k l).unit).of_eventuallyEq
    apply Eventually.of_forall
    intro w
    dsimp only
    rw [Nat.mul_succ,show (n+1)*k+(n+1)+l=(n+1)*k+l+(n+1) by omega,block_eq]

@[expose] public def reciprocal (c : ℂ) (i : ℕ) := (dyn c i)⁻¹

include s in
public lemma regular_difference (i : ℕ) :
    Removable fun w ↦ reciprocal (b.g w) (i+(n+1)) - reciprocal (b.g w) i / w := by
  let k := i/(n+1)
  let l := i%(n+1)
  have u : (n+1)*k+l=i := Nat.div_add_mod _ _
  have m : l ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have r := order b s k m
  have p := block_factor b k l
  rw [u] at r p
  apply (inverse_step r p).congr
  exact Eventually.of_forall fun w ↦ by dsimp only [reciprocal]; rw [block_eq]

end
end MandelbrotArea.Periods.Susceptibility
