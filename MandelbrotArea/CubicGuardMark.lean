module

public import MandelbrotArea.CubicGuardWidth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Sufficient width without a first entry condition
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


/-- The width needed to save a cut follows from the derivative
ratio only when the complementary critical value is close. -/
public theorem mark (p : 0 < R) (w : R = 2*‖critical n c‖)
    (y : ∀ j ≤ n, dist (critical j c) c < τ*R^2 →
      2*τ*‖dyn c (n+1)‖ < ‖dyn c j‖)
    (l : i ≤ n) (h : Chart c R i f g) (d : 256*R ≤ ‖deriv f 0‖)
    (m : Carve.trace c {c} n i ⊆ g '' disk) (a : v ∈ disk) (e : g v = c) :
    Visit c R τ i f g v := by
  have u : MapsTo ((quad c)^[i]) (Carve.trace c {c} n i) (ball 0 R) := by
    rintro _ ⟨x,h,rfl⟩
    rw [mem_singleton_iff] at h
    rw [← iterate_add_apply,Nat.add_sub_of_le l,h,← critical_eq]
    exact mem_ball_zero_iff.mpr (by linarith only [w,p])
  have x₀ := h.inner d m u (mem_image_of_mem _ (mem_singleton c))
  have W := weight h d a e l w x₀
  refine ⟨h,d,a,e,?_⟩
  by_contra! b
  obtain ⟨z,t,Z⟩ := x₀
  have j := b z (mem_ball_zero_iff.mp t).le
  rw [Z,← critical_eq] at j
  have P := y (n-i) (Nat.sub_le ..) j
  linarith only [W,mul_lt_mul_of_pos_right P (sq_pos_of_pos p),
    mul_le_mul_of_nonneg_left (narrow h b) (norm_nonneg (dyn c (n+1)))]

public theorem observed (h : InfiniteReturns c) (d : Saving α C) (p : 0 < R)
    (q : 0 < τ) (b : τ ≤ 1/8) (u : Short σ τ) (w : R = 2*‖critical n c‖)
    (y : ∀ j ≤ n, dist (critical j c) c < τ*R^2 →
      2*τ*‖dyn c (n+1)‖ < ‖dyn c j‖) :
    ∃ i ≤ n, ∃ f g v w, Buffered c i f g v R τ σ α C w ∧
      (quad c)^[n-i] c ∈ g '' ball 0 (1/64) := by
  have M : MapsTo ((quad c)^[n]) {c} (ball 0 R) := by
    rintro _ rfl
    rw [← critical_eq]
    exact mem_ball_zero_iff.mpr (by linarith only [p,w])
  obtain ⟨i,l,f,g,v,m,k,e⟩ := follow_rim d h p q u isPreconnected_singleton
    (mem_singleton c) M (fun _ l _ _ _ ↦ mark p w y l)
  have t : (quad c)^[n-i] c ∈ g '' ball 0 (1/64) := by
    apply k.chart.inner k.depth m _ (mem_image_of_mem _ (mem_singleton c))
    rintro _ ⟨x,r,rfl⟩
    rw [← iterate_add_apply,Nat.add_sub_of_le l]
    exact M r
  rcases lt_or_ge ‖v‖ (1/2) with a|a
  · refine ⟨i,l,f,g,v,1,⟨k.center_control d h p q u a,?_,.inl a⟩,t⟩
    rw [Real.one_rpow]
    have r := mul_le_mul_of_nonneg_right d.limit_large (sq_nonneg (1-‖v‖))
    nlinarith only [a,r,sq_nonneg (‖v‖-1/2)]
  have Y := e.resolve_left a.not_gt
  exact ⟨i,l,f,g,v,_,⟨k.rim_control h p q b u a Y.1,Y.2.le,.inr rfl⟩,t⟩
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
