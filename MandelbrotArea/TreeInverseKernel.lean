module

public import MandelbrotArea.TreeInverseTaylor
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Affine.AddTorsor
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
# The kernel of any single center extends past the closed disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

variable (x : ↑centers)

@[expose] public def response (z : ℂ) :=
  (((determinant x.val z) * (1-z^(duration x.val)/2))⁻¹) * (1-z^(duration x.val)/1)

public lemma denom_ne (d : ‖z‖ ≤ 1) :
    determinant x.val z * (1-z^(duration x.val)/2) ≠ 0 := by
  refine mul_ne_zero (center_nonvanishing x d) (sub_ne_zero.mpr ?_)
  intro k
  have t : (2:ℂ) = z^(duration x.val) := by linear_combination 2*k
  have e := congrArg norm t
  rw [Complex.norm_two,norm_pow] at e
  linarith [pow_le_one₀ (norm_nonneg z) d (n:=duration x.val)]

public lemma response_analytic : AnalyticOnNhd ℂ (response x) (closedBall (0:ℂ) 1) := by
  intro z e
  refine (((finite_analytic x z).fun_mul ?_).fun_inv
    (denom_ne x (mem_closedBall_zero_iff.mp e))).fun_mul ?_
  all_goals fun_prop

public lemma origin_response : atOrigin (response x) = treeKernel x.val (duration x.val) := by
  have d := denom_ne x (z:=0) (by simp)
  have p : 0 < duration x.val := by rw [cycle]; exact Nat.succ_pos _
  have k (y : ℂ) (e : y ≠ 0) : AnalyticAt ℂ (fun z ↦ 1-z^(duration x.val)/y) 0 :=
    analyticAt_const.fun_sub ((analyticAt_id.fun_pow _).fun_div analyticAt_const e)
  have h := (finite_analytic x 0).fun_mul (k 2 (by norm_num))
  have l := origin_mul (h.fun_inv d) (k 1 one_ne_zero)
  change atOrigin (response x) = _ at l
  rw [l,origin_inv h d,origin_mul (finite_analytic x 0) (k 2 (by norm_num)),
    origin_determinant,origin_remove,origin_remove,← clears _ p,← cancel_inverse _ p]
  rfl

public lemma larger_disk (a : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    ∃ r : ℝ, 1 < r ∧ AnalyticOnNhd ℂ f (ball 0 r) := by
  have m : closedBall (0:ℂ) 1 ⊆ {z | AnalyticAt ℂ f z} := fun z h ↦ a z h
  have o : IsOpen {z | AnalyticAt ℂ f z} :=
    isOpen_iff_mem_nhds.mpr fun _ b ↦ AnalyticAt.eventually_analyticAt b
  obtain ⟨ε,v,t⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open o m
  rw [thickening_closedBall v zero_le_one] at t
  exact ⟨ε+1,by linarith,fun _ h ↦ t h⟩

public lemma taylor_eval {r : ℝ} (a : AnalyticOnNhd ℂ f (ball 0 r)) (b : ‖z‖ < r) :
    HasSum (fun i : ℕ ↦ z^i * cf i (atOrigin f)) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball a.differentiableOn
    (mem_ball_zero_iff.mpr b)).congr_fun (fun i ↦ ?_)
  simp [atOrigin,MandelbrotArea.coeff,div_eq_mul_inv,mul_comm,mul_left_comm]

public theorem kernel_decay :
    ∃ r : ℝ, 1 < r ∧ Summable (fun i ↦ r^i * ‖cf i (treeKernel x.val (duration x.val))‖) := by
  obtain ⟨R,d,H⟩ := larger_disk (response_analytic x)
  obtain ⟨r,m,q⟩ := exists_between d
  have b : 0 < r := zero_lt_one.trans m
  have e := (taylor_eval H (z:=r) (by simpa [abs_of_pos b] using q)).summable.norm
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos b,
    origin_response] at e
  exact ⟨r,m,e⟩

public theorem kernel_disappears (w : z^(duration x.val) = 1) (m : ‖z‖ ≤ 1) :
    HasSum (fun i ↦ z^i * cf i (treeKernel x.val (duration x.val))) 0 := by
  obtain ⟨R,d,H⟩ := larger_disk (response_analytic x)
  simpa only [origin_response,show response x z = 0 by simp [response,w]]
    using taylor_eval H (m.trans_lt d)

end
end MandelbrotArea.Periods.Susceptibility
