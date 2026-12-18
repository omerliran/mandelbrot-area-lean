module

public import MandelbrotArea.PushRemainder
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing the logarithm by cancellation of the first moment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

variable {X D : ℕ → ℂ}

variable {ι : Type*} {I : Finset ι} {Y : ι → ℕ → ℂ} {d : ι → ℕ → ℂ} {N : ι → ℕ}
  {α : ι → ℂ}


variable {x : ι → ℂ}

@[expose] public def displacement (I : Finset ι) (α x : ι → ℂ) (z : ℂ) :=
  ∑ i ∈ I, α i * ((z-x i)⁻¹-z⁻¹)

public lemma displ_int (I : Finset ι) (α x : ι → ℂ) (R : ℝ) :
    IntegrableOn (displacement I α x) (ball 0 R) := by
  have h : IntegrableOn (fun z : ℂ ↦ z⁻¹) (ball 0 R) := by simpa using inv_integrable 0 0 R
  exact integrable_finsetSum (f:=fun i z ↦ α i * ((z-x i)⁻¹-z⁻¹)) _
    fun i _ ↦ ((inv_integrable _ _ _).sub h).const_mul _

public lemma inner_mass (I : Finset ι) (α x : ι → ℂ) (p : 0 < r) :
    (∫ z in ball (0:ℂ) r, ‖displacement I α x z‖) ≤ 4*π*r*∑ i ∈ I, ‖α i‖ := by
  have h : IntegrableOn (fun z : ℂ ↦ z⁻¹) (ball 0 r) := by simpa using inv_integrable 0 0 r
  have u (i) (_ : i ∈ I) : IntegrableOn (fun z ↦ (z-x i)⁻¹-z⁻¹) (ball 0 r) :=
    (inv_integrable _ _ _).sub h
  apply (weighted_mass α u).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  simp_rw [show ∀ z : ℂ, ‖(z-x i)⁻¹-z⁻¹‖ = ‖z⁻¹-(z-x i)⁻¹‖ from fun _ ↦ norm_sub_rev _ _]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (near_diff _ p) (norm_nonneg _)

public lemma moment_bound (p : 0 < r) (l : ∀ i ∈ I, ‖x i‖ ≤ r)
    (s : ∑ i ∈ I, α i * x i = 0) (t : 2*r ≤ ‖z‖) :
    ‖displacement I α x z‖ ≤ (∑ i ∈ I, ‖α i‖) * (2*r^2*(‖z‖^3)⁻¹) := by
  have e : displacement I α x z = ∑ i ∈ I, α i * ((z-x i)⁻¹-z⁻¹-x i*(z^2)⁻¹) := by
    simp_rw [mul_sub (α _) (_-_ ) (_*_ ), ← mul_assoc (α _) (x _)]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,s,zero_mul,sub_zero]
    rfl
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i m
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (second_order p (l i m) t) (norm_nonneg _)

public theorem moment_mass (p : 0 < r) (k : 2*r ≤ R) (l : ∀ i ∈ I, ‖x i‖ ≤ r)
    (s : ∑ i ∈ I, α i * x i = 0) :
    (∫ z in ball 0 R, ‖displacement I α x z‖) ≤ 10*π*r*∑ i ∈ I, ‖α i‖ := by
  have v : IntegrableOn (fun z ↦ ‖displacement I α x z‖) (ball 0 R) := (displ_int I α x R).norm
  have a : 0 < 2*r := by positivity
  have d : (∫ z in ball 0 R \ ball 0 (2*r), ‖displacement I α x z‖) ≤
      ∫ z : ℂ in ball 0 R \ ball 0 (2*r), (∑ i ∈ I, ‖α i‖) * (2*r^2*(‖z‖^3)⁻¹) :=
    setIntegral_mono_on (v.mono_set sdiff_subset)
      (((triple_integrable a R).const_mul _).const_mul _)
      (measurableSet_ball.diff measurableSet_ball)
      (fun _ m ↦ moment_bound p l s (le_of_not_gt (mt mem_ball_zero_iff.mpr m.2)))
  rw [setIntegral_sdiff measurableSet_ball v (ball_subset_ball k),
    integral_const_mul,integral_const_mul] at d
  have e := mul_le_mul_of_nonneg_left (triple_mass a k) (show 0 ≤ 2*r^2 by positivity)
  rw [show 2*r^2 * (2*π/(2*r)) = 2*π*r by field_simp] at e
  linarith only [d,mul_le_mul_of_nonneg_left e (show 0 ≤ ∑ i ∈ I, ‖α i‖ by positivity),
    inner_mass I α x a]

end
end MandelbrotArea.Periods.Pushforward
