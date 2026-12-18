module

public import MandelbrotArea.DiskSquares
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite disk projections with a prescribed inner radius
-/

open Set Filter Function Metric
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Univalent.Punctured
noncomputable section

open Periods.Renorm
variable {f g h F : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ} {E : Set ℂ}

variable {U : Set ℂ}

public structure Projection (c : ℂ) (U : Set ℂ) (F : ℂ → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ F disk
  at_zero : F 0 = c
  lifts : ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f disk → f 0 = c → MapsTo f disk U →
    ∃ g : ℂ → ℂ, Pointed g ∧ ∀ z ∈ disk, F (g z) = f z

public lemma Pointed.shrink (p : Pointed f) (l : z ∈ disk) : ‖f z‖ ≤ ‖z‖ := by
  have m : MapsTo f disk (closedBall (f 0) 1) := by
    rw [p.zero]
    exact fun _ v ↦ ball_subset_closedBall (p.into v)
  simpa [p.zero] using Complex.dist_le_div_mul_dist_of_mapsTo_ball p.ana.differentiableOn m l

public lemma Pointed.slope (p : Pointed f) : ‖deriv f 0‖ ≤ 1 := by
  have m : MapsTo f disk (closedBall (f 0) 1) := by
    rw [p.zero]
    exact fun _ v ↦ ball_subset_closedBall (p.into v)
  simpa using Complex.norm_deriv_le_div_of_mapsTo_ball p.ana.differentiableOn m one_pos

public lemma initial (p : 0 < R) (v : U ⊆ ball c R) :
    Projection c U (fun z ↦ c + (R:ℂ)*z) := by
  refine ⟨analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id),
    by simp,?_⟩
  intro f a m t
  have y : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  refine ⟨fun z ↦ (f z-c)/R,⟨fun z b ↦ ((a z b).sub analyticAt_const).div_const,
    fun z b ↦ ?_,by simp [m]⟩,fun z _ ↦ ?_⟩
  · rw [disk,mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
      div_lt_one₀ p,← dist_eq_norm]
    exact mem_ball.mp (v (t b))
  rw [mul_div_cancel₀ _ y,add_sub_cancel]

public lemma Projection.lower (h : Projection c U F) (l : 0 < ρ) (s : ball c ρ ⊆ U) :
    ρ ≤ ‖deriv F 0‖ := by
  let f (z : ℂ) := c + (ρ:ℂ)*z
  have d := ((hasDerivAt_id' (0:ℂ)).const_mul (ρ:ℂ)).const_add c
  obtain ⟨g,t,e⟩ := h.lifts f (analyticOnNhd_const.add
    (analyticOnNhd_const.mul analyticOnNhd_id)) (by simp [f]) (by
      intro z m
      apply s
      rw [mem_ball,dist_eq_norm,show f z - c = (ρ:ℂ)*z by unfold f; ring,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg l.le]
      exact mul_lt_of_lt_one_right l (mem_ball_zero_iff.mp m))
  have b := (h.ana _ (t.into origin)).differentiableAt.hasDerivAt.comp 0
    (t.ana 0 origin).differentiableAt.hasDerivAt
  have y := b.unique (d.congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z mz using e z mz))
  rw [t.zero,mul_one] at y
  have p := congrArg norm y
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg l.le] at p
  exact p.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) t.slope)

public lemma Projection.descend (h : Projection c U F) (l : ‖u‖ < 1) (s : F (u^2) ∉ U) :
    Projection c U (F ∘ square u) ∧
    ‖deriv (F ∘ square u) 0‖ = ‖deriv F 0‖ * (2*‖u‖/(1+‖u‖^2)) := by
  have b := square_map l
  have a := h.ana _ (b.into origin)
  refine ⟨⟨fun _ v ↦ (h.ana _ (b.into v)).comp (b.ana _ v),
    by rw [comp_apply,b.zero,h.at_zero],?_⟩,?_⟩
  · intro f d e t
    obtain ⟨g,j,k⟩ := h.lifts f d e t
    obtain ⟨p,y,x⟩ := square_lift l j (fun z m u ↦ s (by rw [← u,k z m]; exact t m))
    exact ⟨p,y,fun z m ↦ by rw [comp_apply,x z m,k z m]⟩
  rw [deriv_comp _ a.differentiableAt (b.ana _ origin).differentiableAt,
    b.zero,norm_mul,square_deriv l]

end
end MandelbrotArea.Univalent.Punctured
