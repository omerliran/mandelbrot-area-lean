module

public import MandelbrotArea.LittleBoundaryGrowth
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# A nonvanishing holomorphic test for each point of a filled set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

public lemma exterior (h : c ∈ M) (i : z ∈ ann) : external c z ∉ body c := by
  rw [Julia.body_iff h,slice_value h i.1 i.2]
  exact i.2.ne

public lemma parameter (h : c ∈ M) (i : z ∉ body c) : Julia.coord c z ∈ ann := by
  rw [Backward.Tube.Slice.ann,mem_ofPred_eq,coord_norm]
  exact ⟨value_pos _ _,lt_of_le_of_ne (value_le _ _) (mt (Julia.body_iff h).mpr i)⟩

public lemma offset (h : c ∈ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ ann, ‖external c z - z⁻¹‖ ≤ B := by
  obtain ⟨B,b,q⟩ := coord_uniform
  refine ⟨B,b,fun z t ↦ ?_⟩
  simpa only [Backward.Tube.Slice.inverse h t] using q c h (external c z)

public lemma continuous_zero (b : 0 < B) (k : f 0 = 1)
    (u : ∀ z ∈ ann, ‖f z - 1‖ ≤ ‖z‖*B) : ContinuousAt f 0 := by
  rw [Metric.continuousAt_iff]
  intro ε p
  refine ⟨min 1 (ε/B),by positivity,fun z i ↦ ?_⟩
  by_cases t : z = 0
  · simpa [t] using p
  rw [dist_zero_right,lt_min_iff] at i
  rw [dist_eq_norm,k]
  exact (u z ⟨norm_pos_iff.mpr t,i.1⟩).trans_lt ((lt_div_iff₀ b).mp i.2)

/-- Multiplying by z removes the pole at zero. For x in the filled set
the resulting function has no zeros on the entire disk. -/
@[expose] public def test (c x z : ℂ) := 1 + z * (external c z - z⁻¹ - x)

public lemma test_zero (c x : ℂ) : test c x 0 = 1 := by simp [test]

public lemma test_eq (c x : ℂ) (v : z ∈ ann) : test c x z = z * (external c z - x) := by
  have e := norm_pos_iff.mp v.1
  rw [test]
  field_simp
  ring

public lemma test_estimate (h : c ∈ M) (x : ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ ann, ‖test c x z - 1‖ ≤ ‖z‖*B := by
  obtain ⟨B,p,q⟩ := offset h
  refine ⟨B+‖x‖,by positivity,fun z t ↦ ?_⟩
  rw [test,add_sub_cancel_left,norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add_left (q z t) _)) (norm_nonneg _)

public lemma test_analytic (h : c ∈ M) (x : ℂ) : AnalyticOnNhd ℂ (test c x) (ball 0 1) := by
  obtain ⟨B,p,q⟩ := test_estimate h x
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds _ zero_lt_one)]
  refine ⟨?_,continuous_zero p (test_zero _ _) q⟩
  intro z i
  have m : z ∈ ann := ⟨norm_pos_iff.mpr i.2,mem_ball_zero_iff.mp i.1⟩
  have t : DifferentiableAt ℂ (fun z : ℂ ↦ z*(external c z-x)) z :=
    differentiableAt_id.mul ((slice_analytic h z m).differentiableAt.sub_const _)
  exact (t.congr_of_eventuallyEq
    ((Backward.Tube.Slice.open_ann.eventually_mem m).mono fun _ a ↦
      test_eq c x a)).differentiableWithinAt

public lemma test_nonzero (h : c ∈ M) (u : x ∈ body c) (i : z ∈ ball (0:ℂ) 1) :
    test c x z ≠ 0 := by
  by_cases t : z = 0
  · rw [t,test_zero]; exact one_ne_zero
  have m : z ∈ ann := ⟨norm_pos_iff.mpr t,mem_ball_zero_iff.mp i⟩
  rw [test_eq _ _ m]
  exact mul_ne_zero t (sub_ne_zero.mpr fun e ↦ exterior h m (e.symm ▸ u))

public lemma test_bound (h : c ∈ M) (x : ℂ) :
    ∃ A : ℝ, ∀ z ∈ ball (0:ℂ) 1, ‖test c x z‖ < A := by
  obtain ⟨B,p,u⟩ := test_estimate h x
  refine ⟨1+B,fun z i ↦ ?_⟩
  by_cases e : z = 0
  · simpa [e,test_zero] using p
  have d := mem_ball_zero_iff.mp i
  have v := (u z ⟨norm_pos_iff.mpr e,d⟩).trans_lt (mul_lt_of_lt_one_left p d)
  have l := norm_sub_norm_le (test c x z) 1
  rw [norm_one] at l
  linarith

public lemma harnack (h : c ∈ M) (u : x ∈ body c)
    (b : ∀ z ∈ ball (0:ℂ) 1, ‖test c x z‖ < A)
    (i : z ∈ ann) (k : w ∈ ann) (l : C < 1) (t : ‖mobius z w‖ ≤ C) :
    (1-C)*(Real.log A - Real.log ‖test c x z‖) ≤
      (1+C)*(Real.log A - Real.log ‖test c x w‖) := by
  let f := test c x ∘ mobius z
  have a : AnalyticOnNhd ℂ f (ball (0:ℂ) 1) := fun y r ↦
    (test_analytic h x _ (mapsTo_mobius i.2 r)).comp (mobius_analytic i.2 _ r)
  have n (y) (r : y ∈ ball (0:ℂ) 1) : f y ≠ 0 :=
    test_nonzero h u (mapsTo_mobius i.2 r)
  have e := Surgery.Terminal.harnack zero_lt_one ((norm_nonneg _).trans t) l a n
    (fun y r ↦ b _ (mapsTo_mobius i.2 r)) (y:=mobius z w)
    (mem_closedBall_zero_iff.mpr (by simpa using t))
  simpa only [f,comp_apply,mobius_zero,mobius_mobius i.2 k.2] using e

end Rim
end
end MandelbrotArea.Periods.Parapuzzle
