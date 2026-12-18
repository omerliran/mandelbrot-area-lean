module

public import MandelbrotArea.PushCancellation
public import MandelbrotArea.PushCritical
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
# Orbit derivative constraints with exact cancellation

The constraints allow a list of returns with repetitions. The final
inequalities only use absolute values after imposing the two linear
equations over the complex numbers.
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

@[expose] public def annihilates (I : Finset ι) (α x : ι → ℂ) :=
  ∑ i ∈ I, α i * x i = 0

public theorem critical_response {K : ℝ} (s : c ∈ M) (u : ∀ n, dyn c n ≠ 0)
    (p : 0 < r) (q : r ≤ 4) (l : ∀ i ∈ I, ‖critical (N i) c‖ ≤ r)
    (k : ∀ i ∈ I, condition c (N i) ≤ K)
    (v : annihilates I α (fun i ↦ critical (N i) c))
    (b : annihilates I α (fun i ↦ deriv (critical (N i)) c)) :
    ‖∑ i ∈ I, α i‖^2 ≤ 120 * K * r * (∑ i ∈ I, ‖α i‖)^2 := by
  let β i := α i * dyn c (N i)
  have e (i) : β i * invDyn c (N i) = α i := by unfold β invDyn; field_simp [u]
  have a (i) : β i * signed (N i) (invDyn c) = α i * deriv (critical (N i)) c := by
    change β i * (∑ j ∈ Finset.range (N i+1), (dyn c j)⁻¹) = _
    rw [← derivative_ratio u (N i)]
    unfold β
    field_simp [u]
  have y : load I β N (fun _ ↦ invDyn c) ≤ (∑ i ∈ I, ‖α i‖) * K := by
    rw [load,Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro i m
    rw [show β i = α i * dyn c (N i) from rfl,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (k i m) (norm_nonneg _)
  have d := critical_weights (N:=N) (I:=I) (Y:=fun _ j ↦ critical j c)
    (d:=fun _ ↦ invDyn c) (α:=β) (fun i _ ↦ chain u (N i)) (critical_bound s 0)
    (fun _ _ ↦ rfl) p q l (by simp_rw [e]; exact v)
  unfold annihilates at b
  simp only [e,a,b,norm_zero,mul_zero,zero_add] at d
  linarith only [d,mul_le_mul_of_nonneg_right y
    (show 0 ≤ r * ∑ i ∈ I, ‖α i‖ by positivity)]

open Rigidity Rigidity.Backward

public theorem precritical_response {K : ℝ} (j : ‖c‖ ≤ 2) (h : ∀ i ∈ I, Lands c (x i) (N i))
    (p : 0 < r) (q : r ≤ 4) (l : ∀ i ∈ I, ‖x i-c‖ ≤ r) (k : ∀ i ∈ I, sums c (x i) (N i) ≤ K)
    (v : annihilates I α (fun i ↦ x i-c)) (b : annihilates I α (fun i ↦ partialSum c (x i) (N i))) :
    ‖∑ i ∈ I, α i * (derivative c (x i) (N i))⁻¹‖^2 ≤ 120*K*r*(∑ i ∈ I, ‖α i‖)^2 := by
  let d := fun i m ↦ (derivative c (x i) m)⁻¹
  have y : load I α N d ≤ (∑ i ∈ I, ‖α i‖) * K := by
    rw [load,Finset.sum_mul]
    exact Finset.sum_le_sum fun i m ↦ mul_le_mul_of_nonneg_left (k i m) (norm_nonneg _)
  have t := precritical_weights (Y:=fun i ↦ stateAt c (x i)) (N:=N) (I:=I)
    (d:=d) (α:=α) (fun i m ↦ landing (h i m)) j (fun i m ↦ (h i m).end_x) p q l v
  rw [show (∑ i ∈ I, α i * signed (N i) (d i)) = 0 from b,norm_zero,mul_zero,zero_add] at t
  change ‖∑ i ∈ I, α i * d i (N i)‖^2 ≤ _
  linarith only [t,mul_le_mul_of_nonneg_right y
    (show 0 ≤ r * ∑ i ∈ I, ‖α i‖ by positivity)]

end
end MandelbrotArea.Periods.Pushforward
