module

public import MandelbrotArea.PushMoment
public import MandelbrotArea.PushComparison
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
# Cancellation estimates at a common starting or ending point

The endpoint displacements must have vanishing weighted mean.
The weights can be complex.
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

public lemma cancel_mass (b : ℂ) (j : ‖c‖ ≤ 2) (p : 0 < r) (q : r ≤ 4)
    (l : ∀ i ∈ I, ‖x i‖ ≤ r) (s : ∑ i ∈ I, α i * x i = 0) (w : ℂ) :
    (∫ z in ball (0:ℂ) 4, ‖b*(z-w)⁻¹ + displacement I α x (z-c)‖) ≤
      π * (8*‖b‖ + 10*r*∑ i ∈ I, ‖α i‖) := by
  have d : ball (0:ℂ) 4 ⊆ ball c 8 := by
    intro z m
    rw [mem_ball,dist_eq_norm]
    exact (norm_sub_le z c).trans_lt (by linarith [mem_ball_zero_iff.mp m])
  have v : IntegrableOn (fun z ↦ ‖displacement I α x (z-c)‖) (ball c 8) :=
    shift_integrable c (f:=fun z ↦ ‖displacement I α x z‖) (displ_int I α x 8).norm
  have u : IntegrableOn (fun z ↦ displacement I α x (z-c)) (ball 0 4) := by
    have a : IntegrableOn (fun z ↦ (z-c)⁻¹) (ball 0 4) := inv_integrable _ _ _
    unfold displacement
    simp_rw [sub_sub]
    exact integrable_finsetSum (f:=fun i z ↦ α i * ((z-(c+x i))⁻¹-(z-c)⁻¹)) _
      fun i _ ↦ ((inv_integrable _ _ _).sub a).const_mul _
  have t := setIntegral_mono_set v (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ h ↦ d h)
  rw [shifted c 8 (fun z ↦ ‖displacement I α x z‖)] at t
  linarith only [t,extra_pole b u w,moment_mass p (show 2*r ≤ 8 by linarith) l s]

public theorem precritical_weights (s : ∀ i ∈ I, Orbit c (N i) (Y i) (d i)) (j : ‖c‖ ≤ 2)
    (u : ∀ i ∈ I, Y i (N i) = 0) (p : 0 < r) (q : r ≤ 4)
    (l : ∀ i ∈ I, ‖Y i 0-c‖ ≤ r) (v : ∑ i ∈ I, α i * (Y i 0-c) = 0) :
    ‖∑ i ∈ I, α i * d i (N i)‖^2 ≤ 12*load I α N d *
      (8*‖∑ i ∈ I, α i * signed (N i) (d i)‖ + 10*r*∑ i ∈ I, ‖α i‖) := by
  have e (z : ℂ) :
      (∑ i ∈ I, α i * (signed (N i) (d i) * (z-c)⁻¹ + ((z-Y i 0)⁻¹-(z-c)⁻¹) +
        d i (N i) * (z⁻¹-(z-Y i (N i))⁻¹))) =
      (∑ i ∈ I, α i * signed (N i) (d i)) * (z-c)⁻¹ +
        displacement I α (fun i ↦ Y i 0-c) (z-c) := by
    rw [Finset.sum_mul,displacement,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i m
    rw [u i m,sub_zero,sub_self,mul_zero,add_zero,sub_sub_sub_cancel_right,mul_add,mul_assoc]
  have b := combined s j α
  simp_rw [e] at b
  have t := b.trans (mul_le_mul_of_nonneg_left (cancel_mass _ j p q
    (x:=fun i ↦ Y i 0-c) l v c) (by unfold load total; positivity))
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [t]

public theorem critical_weights (s : ∀ i ∈ I, Orbit c (N i) (Y i) (d i)) (j : ‖c‖ ≤ 2)
    (u : ∀ i ∈ I, Y i 0 = c) (p : 0 < r) (q : r ≤ 4)
    (l : ∀ i ∈ I, ‖Y i (N i)‖ ≤ r) (v : ∑ i ∈ I, α i * d i (N i) * Y i (N i) = 0) :
    ‖∑ i ∈ I, α i * d i (N i)‖^2 ≤ 12*load I α N d *
      (8*‖∑ i ∈ I, α i * signed (N i) (d i)‖ + 10*r*∑ i ∈ I, ‖α i * d i (N i)‖) := by
  let β i := -(α i * d i (N i))
  have o : ∑ i ∈ I, β i * Y i (N i) = 0 := by simp only [β,neg_mul,Finset.sum_neg_distrib,v,neg_zero]
  have e (z : ℂ) :
      (∑ i ∈ I, α i * (signed (N i) (d i) * (z-c)⁻¹ + ((z-Y i 0)⁻¹-(z-c)⁻¹) +
        d i (N i) * (z⁻¹-(z-Y i (N i))⁻¹))) =
      (∑ i ∈ I, α i * signed (N i) (d i)) * (z-c)⁻¹ +
        displacement I β (fun i ↦ Y i (N i)) (z-0) := by
    rw [Finset.sum_mul,displacement,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i m
    rw [u i m,sub_zero]
    unfold β
    ring
  have b := combined s j α
  simp_rw [e] at b
  have t := b.trans (mul_le_mul_of_nonneg_left (cancel_mass _
    (show ‖(0:ℂ)‖ ≤ 2 by norm_num) p q (x:=fun i ↦ Y i (N i)) l o c)
    (by unfold load total; positivity))
  simp only [β,norm_neg] at t
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [t]

end
end MandelbrotArea.Periods.Pushforward
