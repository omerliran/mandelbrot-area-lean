module

public import MandelbrotArea.PerturbWideFilled
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A geometric characterization by the conformal radius of the target
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

open Renorm Round

@[expose] public def LargeTargets (x : ℂ) :=
  ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
    ∃ U V φ ψ, QuadraticLike ((quad x)^[n+1]) U V ∧ 0 ∈ filled ((quad x)^[n+1]) U ∧
      Charts x n U V φ ψ ∧ B * ‖critical n x‖ ≤ ‖deriv ψ 0‖

public lemma LargeTargets.infinite (h : LargeTargets x) : InfiniteReturns x := by
  apply (h 1 le_rfl).mono
  rintro n ⟨U,V,φ,ψ,q,p,_⟩
  exact ⟨U,V,q,p⟩

public theorem LargeTargets.deep (h : LargeTargets x) : ArbitrarilyDeep x := by
  refine ⟨4608,by norm_num,fun R b ↦ ?_⟩
  have t : 1 ≤ R^2 := one_le_pow₀ b
  have v : 1 ≤ 10^125*R^2 := by linarith only [t]
  apply ((h _ v).and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨U,V,φ,ψ,q,p,j,e⟩,d⟩
  have a : 4096*‖critical n x‖ ≤ ‖deriv ψ 0‖ :=
    (mul_le_mul_of_nonneg_right (by linarith only [t] : (4096:ℝ) ≤ 10^125*R^2)
      (norm_nonneg _)).trans e
  exact (show Wide x n U V φ ψ from ⟨j,q,p,h.infinite,a⟩).deep d b e

public lemma Deep.charts {W : ℝ} (t : Perturbation.Deep x n K R)
    (p : K < W) (l : neededSpacing K W ≤ R) :
    Charts x n (ball 0 (extent x n W)) (output x n W)
      (dilate (extent x n W)) (coreMap plain x n ∘ dilate ((extent x n W)^2)) := by
  have a : 0 < extent x n W := mul_pos ((zero_lt_one.trans_le t.lower).trans p) t.pos
  have j := chart (sq_pos_of_pos a)
  refine ⟨chart a,DiskMap.of_entire (fun z ↦ (Round.entire x n _).comp
    (analyticAt_const.mul analyticAt_id))
    (BijOn.comp (((t.inner_inj l).mono ball_subset_closedBall).bijOn_image) j.bij),
    by simp [dilate],fun z _ ↦ ?_⟩
  rw [← small_eq,comp_apply]
  simp [dilate,mul_pow]

public theorem ArbitrarilyDeep.large (h : ArbitrarilyDeep x) : LargeTargets x := by
  intro B d
  have a := h.recurs
  obtain ⟨K,p,k⟩ := h
  let W := 1024+K+64*B
  have v : 1024 ≤ W := by unfold W;linarith
  have m : K < W := by unfold W;linarith
  have l : 1 ≤ neededSpacing K W := by
    unfold neededSpacing;linarith only [show 0 ≤ 256*W^2*K by positivity]
  apply (k _ l).mono
  intro n t
  have c := t.charts m le_rfl
  refine ⟨_,_,_,_,t.round a v le_rfl,t.contains m,c,?_⟩
  have e : deriv (dilate (extent x n W)) 0 = (extent x n W : ℂ) := by
    unfold dilate
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (extent x n W:ℂ)).deriv
  have b : 0 < extent x n W := mul_pos (by linarith) t.pos
  rw [c.derivative,e,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg b.le,← iterate_origin]
  have f := t.floor a (show 2 ≤ neededSpacing K W from le_add_of_nonneg_left (by positivity))
  have j : 64*B ≤ W^2 := by
    have : 64*B ≤ W := by unfold W;linarith
    nlinarith only [v,this]
  have q := mul_le_mul_of_nonneg_right j t.pos.le
  have s := mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ W^2*‖(quad x)^[n+1] 0‖)
  unfold extent
  linarith only [s,q]

public theorem large_iff : LargeTargets x ↔ ArbitrarilyDeep x :=
  ⟨LargeTargets.deep,ArbitrarilyDeep.large⟩

public theorem Model.large (A : Model H T e) (h : x ∈ closure attracting)
    (v : LargeTargets x) : LargeTargets (A.transform x) := (A.deep h v.deep).large

end
end MandelbrotArea.Periods.Perturbation
