module

public import MandelbrotArea.TreeInverseSecant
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
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Leading coefficient of one derivative circuit in multiplier coordinates
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

variable (b : Branch a n 1)

include b in
public lemma returns_first : critical n a = 0 := by
  have e := (periodic b (mem_ball_self b.pos)).1
  rwa [b.center,b.marked,point,zero_start] at e

public lemma critical_period (v : critical n a = 0) (i : ℕ) :
    critical i a = critical (i%(n+1)) a := by
  have u : IsPeriodicPt (quad a) (n+1) 0 := (zero_start a n).trans v
  have x : IsPeriodicPt (quad a) (n+1) a := by simpa [quad] using u.apply
  have s := (x.mul_const (i/(n+1))).eq
  rw [critical_eq,critical_eq]
  conv => lhs; rw [← Nat.mod_add_div i (n+1)]
  rw [iterate_add_apply,s]

public lemma circuit_change (s : ∀ j < n, critical j a ≠ 0) (i : ℕ) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ L 0 = -((dyn a (i%(n+1)))⁻¹/2) ∧
    ∀ᶠ w in 𝓝 0, block b i w = w + dyn (b.g w) i * w^2*L w := by
  let l := i%(n+1)
  have m : l ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have kn : n-l+l = n := Nat.sub_add_cancel m
  have ag := b.analytic 0 (mem_ball_self b.pos)
  have ap := b.cycle 0 (mem_ball_self b.pos)
  have h := (critical_entire i).analyticAt (b.g 0) |>.comp ag
  have d : critical i (b.g 0) = point (b.g 0) (b.p 0) (i+1) := by
    rw [b.marked,point,zero_start]
  have y := (along ag ap (i+1)).1
  have t : point (b.g 0) (critical i (b.g 0)) (n-l) = 0 := by
    rw [b.center,critical_period (returns_first b) i,point,critical_eq,← iterate_add_apply,
      show n-l+i%(n+1) = n from kn,← critical_eq,returns_first b]
  obtain ⟨V,v,r,x⟩ := through_zero ag (f:=fun w ↦ critical i (b.g w)) h y d t l
  obtain ⟨A,u,p,e⟩ := separation b s i
  refine ⟨_,u.fun_mul v,?_,?_⟩
  · rw [p,r,b.center,critical_period (returns_first b) i,critical_eq]
    have j : dyn a n = mulAt a (point a a l) (n-l)*dyn a l := by
      have u' := NeutralCycle.weight_add a a (n-l) l
      rw [kn] at u'
      exact u'
    change -((2*dyn a n)⁻¹)^2 * (2*(mulAt a (point a a l) (n-l))^2 * dyn a l) =
      -((dyn a l)⁻¹/2)
    have sn := center_nonzero s n le_rfl
    have sl := center_nonzero s l m
    field_simp
    rw [j]
    ring
  · filter_upwards [e,ball_mem_nhds (0:ℂ) b.pos] with w R W
    have k := x w
    obtain ⟨Y,Q⟩ := periodic b W
    rw [show l+(n-l+1) = n+1 by omega,
      NeutralCycle.weight_turn (Nat.succ_pos _) Y (i+1),Q,R] at k
    rw [block]
    linear_combination k

end
end MandelbrotArea.Periods.Susceptibility
