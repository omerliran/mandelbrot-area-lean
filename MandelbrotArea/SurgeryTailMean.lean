module

public import MandelbrotArea.SurgeryTails
import Mathlib.Analysis.Complex.MeanValue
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
# A contour test for actual attracting centers at arbitrary times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

/-- A centered analytic map into the parameter plane need only have
controlled average tail derivative along its outer contour. -/
public theorem mean_bound (V : ↑components) (n : ℕ)
    (u : AnalyticOnNhd ℂ f (closedBall 0 1)) (h : f 0 = (central V).val) :
    (‖deriv f 0‖ * jac V)^(n/period V) ≤
      Real.circleAverage (fun z ↦ ‖tail n (n%period V) (f z)‖) 0 1 := by
  let k := n/period V
  obtain ⟨g,d,b,y⟩ := tail_factor V n
  let F := fun z ↦ dslope f 0 z ^ k * g (f z)
  have v : AnalyticOnNhd ℂ F (closedBall 0 1) :=
    fun z m ↦ (((u z m).dslope (c:=0)).fun_pow _).mul ((d _).comp (u z m))
  have e : ‖F 0‖ = (‖deriv f 0‖ * jac V)^k := by
    unfold F
    rw [dslope_same,h,norm_mul,norm_pow,y,mul_pow]
  have w : Real.circleAverage F 0 1 = F 0 := by
    apply DiffContOnCl.circleAverage
    rw [abs_one]
    exact (v.mono (closure_ball_subset_closedBall)).differentiableOn.diffContOnCl
  rw [← e,← w]
  refine Real.norm_circleAverage_le_circleAverage_norm.trans_eq
    (Real.circleAverage_congr_sphere ?_)
  intro z m
  have r : ‖z‖ = 1 := by simpa using m
  have q := sub_smul_dslope f 0 z
  rw [sub_zero,smul_eq_mul,h] at q
  change ‖F z‖ = ‖tail n (n%period V) (f z)‖
  unfold F
  rw [b,← q,mul_pow,mul_assoc]
  symm
  rw [norm_mul,norm_pow,r,one_pow,one_mul]

public lemma mean_score (v : period V ≤ n)
    (u : AnalyticOnNhd ℂ f (closedBall 0 1)) (h : f 0 = (central V).val)
    (e : 0 ≤ B) (a : Real.circleAverage (fun z ↦ ‖tail n (n%period V) (f z)‖) 0 1
      ≤ B^(n/period V)) : ‖deriv f 0‖ * jac V ≤ B := by
  have l : 0 < n/period V := Nat.div_pos v (period_pos V)
  exact (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) (jac_pos _).le) e l.ne').mp
    ((mean_bound V n u h).trans a)

public theorem tail_score (v : period V ≤ n)
    (u : AnalyticOnNhd ℂ f (closedBall 0 1)) (h : f 0 = (central V).val)
    (e : 0 ≤ B)
    (a : ∀ z ∈ sphere (0:ℂ) 1, ‖tail n (n%period V) (f z)‖ ≤ B^(n/period V)) :
    ‖deriv f 0‖ * jac V ≤ B := by
  have y : AnalyticOnNhd ℂ ((tail n (n%period V)) ∘ f) (closedBall 0 1) :=
    fun z m ↦ (tail_analytic _ _ _).comp (u z m)
  apply mean_score v u h e
  apply Real.circleAverage_mono_on_of_le_circle
  · apply ContinuousOn.circleIntegrable zero_le_one
    exact y.continuousOn.norm.mono sphere_subset_closedBall
  simpa only [abs_one] using a

end
end MandelbrotArea.Periods.Surgery
