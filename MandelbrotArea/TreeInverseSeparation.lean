module

public import MandelbrotArea.TreeInverseTree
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
# The normalized difference between the critical and the marked periodic orbits
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

variable (b : Branch a n 1)

public lemma center_nonzero (s : ∀ i < n, critical i a ≠ 0) (l : ℕ) (d : l ≤ n) :
    dyn a l ≠ 0 := by
  induction l with
  | zero => exact one_ne_zero
  | succ j ih =>
    rw [dyn_succ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (s _ d)) (ih (by omega))

/-- A product identity across a potentially zero mark. -/
public lemma complementary (i : ℕ) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T 0 ∧ ∀ᶠ w in 𝓝 0,
      point (b.g w) (b.p w) i * T w = w := by
  have h := b.analytic 0 (mem_ball_self b.pos)
  have u := b.cycle 0 (mem_ball_self b.pos)
  refine ⟨fun w ↦ 2*mulAt (b.g w) (point (b.g w) (b.p w) (i+1)) n,
    analyticAt_const.fun_mul (along h (along h u (i+1)).1 n).2,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) b.pos] with w m
  obtain ⟨r,t⟩ := periodic b m
  rw [← NeutralCycle.weight_turn (Nat.succ_pos _) r i,step_multiplier] at t
  rw [point_step]
  linear_combination t

public lemma mark_over_multiplier (s : ∀ i < n, critical i a ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = (2*dyn a n)⁻¹ ∧
      ∀ᶠ w in 𝓝 0, b.p w = w*A w := by
  let T := fun w ↦ 2*mulAt (b.g w) (point (b.g w) (b.p w) 1) n
  have h := b.analytic 0 (mem_ball_self b.pos)
  have u := b.cycle 0 (mem_ball_self b.pos)
  have v : AnalyticAt ℂ T 0 :=
    analyticAt_const.fun_mul (along h (along h u 1).1 n).2
  have t : T 0 = 2*dyn a n := by
    unfold T
    rw [b.center,b.marked,point,zero_start]
    rfl
  have d : T 0 ≠ 0 := by rw [t]; exact mul_ne_zero (by norm_num) (center_nonzero s _ le_rfl)
  refine ⟨_,v.fun_inv d,congrArg Inv.inv t,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) b.pos,v.continuousAt.eventually_ne d] with w m q
  rw [← div_eq_mul_inv,eq_div_iff q]
  have e := (periodic b m).2
  rw [step_multiplier] at e
  change _ * (2 * mulAt (b.g w) (quad (b.g w) (b.p w)) n) = _
  linear_combination e

public lemma separation_step (y z U T : ℂ) (d : y-z = U*z*T) (e : 1+U*T ≠ 0) :
    (y+z) = 2*y * ((1+U*T/2)/(1+U*T)) := by
  rw [← mul_div_assoc,eq_div_iff e]
  linear_combination -d

public lemma separation (s : ∀ j < n, critical j a ≠ 0) (i : ℕ) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = -((2*dyn a n)⁻¹)^2 ∧
      ∀ᶠ w in 𝓝 0, critical i (b.g w) - point (b.g w) (b.p w) (i+1) =
        dyn (b.g w) i * w^2 * A w := by
  induction i with
  | zero =>
    obtain ⟨A,h,t,m⟩ := mark_over_multiplier b s
    refine ⟨_,(h.fun_pow 2).fun_neg,by rw [t],?_⟩
    filter_upwards [m] with w v
    change b.g w - ((b.p w)^2+b.g w) = 1*w^2*(-(A w)^2)
    rw [v]
    ring
  | succ i ih =>
    obtain ⟨A,h,t,m⟩ := ih
    obtain ⟨T,v,p⟩ := complementary b (i+1)
    let U := fun w ↦ dyn (b.g w) i * w * A w
    have ag := b.analytic 0 (mem_ball_self b.pos)
    have ad : AnalyticAt ℂ U 0 :=
      (((along ag ag i).2).fun_mul analyticAt_id).fun_mul h
    have F := ad.fun_mul v
    have e : AnalyticAt ℂ (fun w ↦ 1+U w*T w) 0 := analyticAt_const.fun_add F
    have d : 1+U 0*T 0 ≠ 0 := by simp [U]
    refine ⟨fun w ↦ A w*((1+U w*T w/2)/(1+U w*T w)),h.fun_mul ((analyticAt_const.fun_add (F.fun_div analyticAt_const
      (by norm_num : (2:ℂ) ≠ 0))).fun_div e d),by simp [U,t],?_⟩
    filter_upwards [m,p,e.continuousAt.eventually_ne d] with w r o J
    let y := critical i (b.g w)
    let z := point (b.g w) (b.p w) (i+1)
    have E : y-z = U w*z*T w := by
      rw [mul_assoc (U w),show z*T w = w from o,r]
      unfold U
      ring
    have L := separation_step y z (U w) (T w) E J
    rw [dyn_succ,point_step _ _ (i+1),critical_eq,iterate_succ_apply',← critical_eq]
    change y^2 + b.g w - (z^2 + b.g w) =
      2*y*dyn (b.g w) i*w^2*(A w*((1+U w*T w/2)/(1+U w*T w)))
    rw [show y^2 + b.g w - (z^2+b.g w) = (y-z)*(y+z) by ring,L,
      show y-z = _ from r]
    ring

end
end MandelbrotArea.Periods.Susceptibility
