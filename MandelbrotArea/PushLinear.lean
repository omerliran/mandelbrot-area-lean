module

public import MandelbrotArea.PushUpper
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
# Transfer loss for complex linear combinations of orbit segments

Orbit lengths, initial points and weights can all vary. Only the
parameter has to be the same throughout the family.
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


public lemma Sends.weighted {h g : ι → ℂ → ℂ} (s : ∀ i ∈ I, Sends c (h i) (g i)) (α : ι → ℂ) :
    Sends c (fun z ↦ ∑ i ∈ I, α i * h i z) (fun z ↦ ∑ i ∈ I, α i * g i z) := by
  have e : ∀ᵐ z : ℂ ∂volume, ∀ i ∈ I, h i z + h i (-z) = (2*z)^2 * g i (quad c z) :=
    (I.eventually_all).mpr s
  filter_upwards [e] with z v
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i m
  rw [← mul_add, v i m, mul_left_comm]

public lemma weighted_mass {h : ι → ℂ → ℂ} (α : ι → ℂ)
    (u : ∀ i ∈ I, IntegrableOn (h i) S) :
    (∫ z in S, ‖∑ i ∈ I, α i * h i z‖) ≤ ∑ i ∈ I, ‖α i‖ * ∫ z in S, ‖h i z‖ := by
  have v (i) (m : i ∈ I) : IntegrableOn (fun z ↦ ‖α i‖ * ‖h i z‖) S :=
    (u i m).norm.const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ v]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_finsetSum _ v)
  filter_upwards with z
  simpa only [norm_mul] using norm_sum_le I (fun i ↦ α i * h i z)

@[expose] public def load (I : Finset ι) (α : ι → ℂ) (N : ι → ℕ) (d : ι → ℕ → ℂ) :=
  ∑ i ∈ I, ‖α i‖ * total (N i) (d i)

/-- A single pole at zero is used for the entire combination. -/
public theorem combined (s : ∀ i ∈ I, Orbit c (N i) (Y i) (d i)) (j : ‖c‖ ≤ 2) (α : ι → ℂ) :
    π*‖∑ i ∈ I, α i * d i (N i)‖^2 ≤ 12*load I α N d *
      ∫ z in ball (0:ℂ) 4, ‖∑ i ∈ I, α i * (signed (N i) (d i) * (z-c)⁻¹ +
        ((z-Y i 0)⁻¹-(z-c)⁻¹) + d i (N i) * (z⁻¹-(z-Y i (N i))⁻¹))‖ := by
  let h := fun i ↦ poles (N i) (Y i) (d i)
  let g := fun i ↦ pushed c (N i) (Y i) (d i)
  let a := ∑ i ∈ I, α i * d i (N i)
  by_cases e : a = 0
  · change π*‖a‖^2 ≤ _
    rw [e, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    unfold load total
    positivity
  have t : ‖a‖ ≤ load I α N d := by
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (last_le _ _) (norm_nonneg _)
  have v : ∀ i ∈ I, Sends c (h i) (g i) := fun i m ↦ (s i m).transfer
  have u (r) (i) (_ : i ∈ I) : IntegrableOn (h i) (ball 0 r) := poles_integrable _ _ _ _
  have k (r) (p : 0 < r) (_ : r ≤ 4) :
      (∫ z in ball (0:ℂ) r, ‖∑ i ∈ I, α i * h i z‖) ≤ 6*π*r^2*load I α N d := by
    apply (weighted_mass α (u r)).trans
    rw [load, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i m ↦ ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((s i m).local_mass p) (norm_nonneg _)
  have b := loss j (Sends.weighted v α)
    (integrable_finsetSum (f:=fun i z ↦ α i*h i z) _ fun i m ↦ (u 4 i m).const_mul _)
    (integrable_finsetSum (f:=fun i z ↦ α i*g i z) _
      fun i _ ↦ (pushed_integrable _ _ _ _).const_mul _)
    (norm_pos_iff.mpr e) t k
  have y (z : ℂ) :
      (∑ i ∈ I, α i * h i z) + a / z - (∑ i ∈ I, α i * g i z) =
        ∑ i ∈ I, α i * (signed (N i) (d i) * (z-c)⁻¹ +
          ((z-Y i 0)⁻¹-(z-c)⁻¹) + d i (N i) * (z⁻¹-(z-Y i (N i))⁻¹)) := by
    unfold a h g
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i m
    rw [← (s i m).error, mul_sub, mul_add, mul_div_assoc]
  simp_rw [y] at b
  exact b

end
end MandelbrotArea.Periods.Pushforward
