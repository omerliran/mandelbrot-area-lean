module

public import MandelbrotArea.PerturbFloor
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
# Quadratic-like restrictions with a round source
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

open Renorm

namespace Round
@[expose] public def dilate (r : ℝ) (z : ℂ) := (r:ℂ)*z

public lemma chart (u : 0 < r) : DiskMap (dilate r) (ball 0 r) := by
  have q : (r:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  have v (z : ℂ) : dilate r z ∈ ball 0 r ↔ z ∈ disk := by
    rw [dilate,disk,mem_ball_zero_iff,mem_ball_zero_iff,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg u.le]
    constructor
    · intro t; apply lt_of_mul_lt_mul_left _ u.le; rwa [mul_one]
    exact mul_lt_of_lt_one_right u
  refine DiskMap.of_entire (fun z ↦ analyticAt_const.mul analyticAt_id)
    ⟨fun z ↦ (v z).mpr,fun _ _ _ _ p ↦ mul_left_cancel₀ q p,?_⟩
  intro z t
  have e : dilate r (z/r) = z := mul_div_cancel₀ _ q
  exact ⟨_,(v _).mp (e.symm ▸ t),e⟩

public lemma inside (h : z ∈ ball (0:ℂ) r) : z^2 ∈ ball (0:ℂ) (r^2) := by
  rw [mem_ball_zero_iff,norm_pow]
  exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp h) (norm_nonneg _) (by norm_num)

public lemma preimage (u : 0 < r) (b : InjOn g (closedBall 0 (r^2)))
    {K : Set ℂ} (k : K ⊆ g '' ball 0 (r^2)) :
    ball (0:ℂ) r ∩ (fun z ↦ g (z^2)) ⁻¹' K = closedBall (0:ℂ) r ∩ (fun z ↦ g (z^2)) ⁻¹' K := by
  refine Subset.antisymm (inter_subset_inter_left _ ball_subset_closedBall) ?_
  rintro z ⟨m,t⟩
  have h := mem_closedBall_zero_iff.mp m
  obtain ⟨w,p,d⟩ := k t
  have e : w = z^2 := b (ball_subset_closedBall p) (mem_closedBall_zero_iff.mpr
    (by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) h 2)) d
  rw [e,mem_ball_zero_iff,norm_pow] at p
  exact ⟨mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg z]),t⟩

public theorem restriction (u : 0 < r) (l : ∀ z, AnalyticAt ℂ g z)
    (b : InjOn g (closedBall 0 (r^2))) (d : closedBall (0:ℂ) r ⊆ g '' ball 0 (r^2)) :
    QuadraticLike (fun z ↦ g (z^2)) (ball 0 r) (g '' ball 0 (r^2)) := by
  let ψ := g ∘ dilate (r^2)
  have j := chart (sq_pos_of_pos u)
  have z : DiskMap ψ (g '' ball 0 (r^2)) := DiskMap.of_entire
    (fun w ↦ (l _).comp (analyticAt_const.mul analyticAt_id))
    (BijOn.comp ((b.mono ball_subset_closedBall).bijOn_image) j.bij)
  have w : closure (ball (0:ℂ) r) = closedBall 0 r := closure_ball _ u.ne'
  have a (x : ℂ) : AnalyticAt ℂ (fun z ↦ g (z^2)) x := (l _).comp (analyticAt_id.pow 2)
  refine ⟨isOpen_ball,z.bij.image_eq ▸ z.openImage _ isOpen_ball Subset.rfl,
    by rw [w];exact isCompact_closedBall _ _,by rw [w];exact d,
    fun x _ ↦ a x,fun x hx ↦ ⟨x^2,inside hx,rfl⟩,?_,
    dilate r,ψ,chart u,z,by simp [dilate],?_⟩
  · intro K k s
    rw [preimage u b k]
    exact (isCompact_closedBall _ _).inter_right (s.isClosed.preimage
      (continuous_iff_continuousAt.mpr fun z ↦ (a z).continuousAt))
  · intro z _
    simp [ψ,dilate,mul_pow]

end Round

end
end MandelbrotArea.Periods.Perturbation
