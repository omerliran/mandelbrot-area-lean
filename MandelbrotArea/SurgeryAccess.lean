module

public import MandelbrotArea.SurgeryTailRim
public import MandelbrotArea.SurgeryTailEscape
public import MandelbrotArea.SurgeryAffine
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
# A single disk criterion using complete cycles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

/-- One disk in parameter space with a marked center. Only a single
circle average of a dynamical derivative tail is required. -/
@[expose] public def Access (c : ℂ) (V : ↑components) (n : ℕ) (s B : ℝ) : Prop :=
  period V ≤ n ∧ ∃ (f : ℂ → ℂ) (w : ℂ),
    AnalyticOnNhd ℂ f (closedBall 0 1) ∧ InjOn f (ball 0 1) ∧
    f 0 = (central V).val ∧ ‖w‖ < s ∧ f w = c ∧
    Real.circleAverage (fun z ↦ ‖tail n (n%period V) (f z)‖) 0 1 ≤ B^(n/period V)

public theorem Access.score (e : Access c V n s B) (b : 0 ≤ B) (l : s < 1) :
    dist c (central V).val * jac V ≤ B/(1-s)^2 := by
  obtain ⟨v,f,w,u,d,y,q,h,a⟩ := e
  have z := chart_slope (u.mono ball_subset_closedBall) d q.le l
  rw [y,h] at z
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr l) 2)]
  linarith only [mul_le_mul_of_nonneg_right z (jac_pos V).le,mean_score v u y b a]

public theorem Access.chart (e : Access c V n s B) (u : c ∉ attracting)
    (b : 0 < B) (l : s < 1) :
    Distortion.Chart c V (1/(4*(B/(1-s)^2))) (16*π) :=
  chart_at_center u (div_pos b (pow_pos (sub_pos.mpr l) _)) (e.score b.le l)

public lemma factor_power (B : ℝ) (b : 1 ≤ B) (p : 0 < n) (u : 0 ≤ A) (v : m ≤ n) :
    A * B^m ≤ ((1+A)*B)^n := by
  have g := one_pos.trans_le b
  have h : A ≤ (1+A)^n := by
    apply le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ 1+A by linarith) (show 1 ≤ n from p))
  rw [mul_pow]
  exact mul_le_mul h (pow_le_pow_right₀ b v) (by positivity) (by positivity)

/-- A fixed component cannot provide such disks at unbounded times.
The proof uses only the non-attraction assumption at c. -/
public theorem no_fixed (u : c ∉ attracting) (V : ↑components) (b : 1 ≤ B) (l : s < 1) :
    ∀ᶠ n : ℕ in atTop, ¬ Access c V n s B := by
  let d := dist c (central V).val
  let t := (1+s)/2
  have q : t < 1 := by unfold t; linarith
  let A := 1/(1-t)
  have p : 0 ≤ A := div_nonneg zero_le_one (sub_pos.mpr q).le
  have v : 1 ≤ (1+A)*B := one_le_mul_of_one_le_of_one_le (by linarith) b
  have r : 0 < thickness s * d := mul_pos (thickness_pos l) (center_dist_pos u _)
  filter_upwards [frontier_escape v r (period V)] with n h x
  obtain ⟨a,f,w,g,i,y,m,c₀,k⟩ := x
  have qe := g.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall l.le) :
    ball (0:ℂ) s ⊆ closedBall 0 1)
  have z := (convex_ball _ _).isPreconnected.image f qe.continuousOn
  have o := mem_ball_zero_iff.mpr m
  obtain ⟨_,⟨j,e,rfl⟩,y₀⟩ := crosses u z
    ⟨0,mem_ball_self ((norm_nonneg _).trans_lt m),y⟩ ⟨w,o,c₀⟩
  obtain ⟨z₀,t₀,large⟩ := h (f j) y₀
  have y₁ := chart_thick (g.mono ball_subset_closedBall) i m.le (mem_ball_zero_iff.mp e).le l
  rw [c₀,y] at y₁
  obtain ⟨z₁,zq,rfl⟩ := y₁ t₀
  have z₂ : AnalyticOnNhd ℂ (tail n (n%period V) ∘ f) (closedBall 0 1) :=
    fun z t ↦ (tail_analytic _ _ _).comp (g z t)
  exact (large _ (Nat.mod_lt n (period_pos V))).not_ge
    ((cauchy_inside z₂ (mem_ball_zero_iff.mp zq).le q).trans
      ((mul_le_mul_of_nonneg_left k p).trans
        (factor_power _ b ((period_pos _).trans_le a) p (Nat.div_le_self _ _))))

end
end MandelbrotArea.Periods.Surgery
