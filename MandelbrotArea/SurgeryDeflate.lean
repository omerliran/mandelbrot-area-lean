module

public import MandelbrotArea.SurgeryLogBound
public import MandelbrotArea.PolarSplit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Removing roots at a geometric gain in the norm budget
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector

/-- A base value and a relative upper bound on the unit disk. -/
public structure Control (f : ℂ → ℂ) (n : ℕ) : Prop where
  analytic : AnalyticOnNhd ℂ f (closedBall 0 1)
  nonzero : f 0 ≠ 0
  bounded : ∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ (2:ℝ)^n * ‖f 0‖

public lemma on_boundary (u : AnalyticOnNhd ℂ f (closedBall 0 1))
    (b : ∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ ≤ B) (x) (m : x ∈ closedBall (0:ℂ) 1) :
    ‖f x‖ ≤ B := by
  rw [← closure_ball _ one_ne_zero] at u m
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    u.differentiableOn.diffContOnCl ?_ m
  rwa [frontier_ball _ one_ne_zero]

public lemma divide (h : f a = 0) (z : ℂ) : (z-a)*dslope f a z = f z := by
  simpa only [smul_eq_mul,h,sub_zero] using sub_smul_dslope f a z

public lemma Control.origin (b : Control f n) (h : f a = 0) :
    a ≠ 0 ∧ dslope f a 0 ≠ 0 ∧ ‖f 0‖ = ‖a‖ * ‖dslope f a 0‖ := by
  have e := divide h 0
  exact ⟨fun k ↦ b.nonzero (k ▸ h),fun k ↦ b.nonzero (by rw [← e,k,mul_zero]),
    by rw [← e,norm_mul,zero_sub,norm_neg]⟩

public lemma Control.improve (b : Control f n) (h : f a = 0) (d : ‖a‖ < 1/4)
    (x) (m : x ∈ closedBall (0:ℂ) 1) :
    2 * ‖dslope f a x‖ ≤ (2:ℝ)^n * ‖dslope f a 0‖ := by
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine on_boundary (fun _ z ↦ (b.analytic _ z).dslope) ?_ x m
  intro z u
  have l : 1/2 ≤ ‖z-a‖ :=
    by linarith only [norm_sub_norm_le z a,mem_sphere_zero_iff_norm.mp u,d]
  have v := b.bounded z (sphere_subset_closedBall u)
  rw [← divide h,norm_mul,(b.origin h).2.2] at v
  have y := le_trans (mul_le_mul_of_nonneg_right l (norm_nonneg _)) v
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith only [y,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right d.le (norm_nonneg (dslope f a 0)))
    (by positivity : 0 ≤ (2:ℝ)^n)]

public lemma Control.reduce (b : Control f (n+1)) (h : f a = 0) (d : ‖a‖ < 1/4) :
    Control (dslope f a) n := by
  refine ⟨fun _ z ↦ (b.analytic _ z).dslope,(b.origin h).2.1,fun x m ↦ ?_⟩
  have l := b.improve h d x m
  rw [pow_succ] at l
  linarith only [l]

public lemma Control.exists_step (b : Control f n) (h : f a = 0) (d : ‖a‖ < 1/4) :
    0 < n := by
  have y := b.improve h d 0 (mem_closedBall_self zero_le_one)
  by_contra! l
  rw [Nat.eq_zero_of_le_zero l,pow_zero] at y
  linarith only [y,norm_pos_iff.mpr (b.origin h).2.1]

public lemma Control.log_remove (b : Control f n) (h : f a = 0) (m : ℕ) :
    logarithmic f m + (a^(m+1))⁻¹ = logarithmic (dslope f a) m := by
  obtain ⟨e,p,_⟩ := b.origin h
  let g := dslope f a
  have y : AnalyticAt ℂ f 0 := b.analytic _ (mem_closedBall_self zero_le_one)
  have q : AnalyticAt ℂ g 0 := y.dslope
  have t : AnalyticAt ℂ (fun z ↦ (a-z)⁻¹) 0 :=
    (analyticAt_const.fun_sub analyticAt_id).fun_inv (by simpa using e)
  unfold logarithmic
  rw [← Susceptibility.geom_coeff e,← coeff_add (y.deriv.fun_div y b.nonzero) t]
  refine coeff_congr ?_ m
  filter_upwards [q.eventually_analyticAt,q.continuousAt.eventually_ne p,
    eventually_ne_nhds e.symm] with z k l r
  have w := (((hasDerivAt_id' z).sub_const a).mul k.differentiableAt.hasDerivAt).congr_of_eventuallyEq
    (show f =ᶠ[𝓝 z] (fun x ↦ x-a) * g from Eventually.of_forall fun x ↦ (divide h x).symm)
  change deriv f z / f z + (a-z)⁻¹ = deriv g z / g z
  rw [w.deriv,show f z = (z-a)*g z from (divide h z).symm]
  have v := sub_ne_zero.mpr r
  have v' := sub_ne_zero.mpr r.symm
  field_simp
  ring

end Detector

end
end MandelbrotArea.Periods.Surgery
