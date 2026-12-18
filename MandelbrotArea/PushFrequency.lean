module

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

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A spectral parameter in the finite transfer equation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

variable {τ : ℂ}

public theorem spectral_loss (j : ‖c‖ ≤ 2) (s : Sends c (fun z ↦ τ*H z) G)
    (d : ‖τ‖ ≤ 1) (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4))
    (p : 0 < ‖a‖) (l : ‖a‖ ≤ B)
    (h : ∀ r : ℝ, 0 < r → (∫ z in ball 0 r, ‖H z‖) ≤ 6*π*r^2*B) :
    π*‖a‖^2 ≤ 12*B * (∫ z in ball (0:ℂ) 4, ‖H z+a/z-G z‖) := by
  let r := ‖a‖/(12*B)
  have y := p.trans_le l
  have b : 0 < r := by unfold r; positivity
  have e : r ≤ 4 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have t := compare j v.norm (budget_integrable u a r) (room _ _ _) (by
    filter_upwards [s] with z k
    rw [← norm_mul,← k,← mul_add,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) d).trans (pair _ _ _ _))
  rw [drop_mass u a b e] at t
  have k : IntegrableOn (fun z ↦ H z+a/z) (ball (0:ℂ) 4) := u.add (center a 4)
  have x : (∫ z in ball (0:ℂ) 4, ‖H z+a/z‖ - ‖G z‖) ≤
      ∫ z in ball (0:ℂ) 4, ‖H z+a/z-G z‖ :=
    setIntegral_mono_on (k.norm.sub v.norm) (k.sub v).norm measurableSet_ball
      (fun z _ ↦ norm_sub_norm_le (H z+a/z) (G z))
  rw [integral_sub k.norm v.norm] at x
  have m : 2*π*r*‖a‖ - 12*π*r^2*B = π*‖a‖^2/(12*B) := by
    unfold r
    field_simp
    ring
  rw [mul_comm (12*B),← div_le_iff₀ (by positivity),← m]
  linarith only [t,x,h r b]

@[expose] public def tune (τ : ℂ) (D : ℕ → ℂ) (i : ℕ) := τ^i * D i

public lemma tuned_bound (d : ‖τ‖ ≤ 1) (D : ℕ → ℂ) (i : ℕ) :
    ‖tune τ D i‖ ≤ ‖D i‖ := by
  rw [tune,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) d)

namespace Orbit
variable (s : Orbit c n X D)
include s

public theorem tuned_transfer (τ : ℂ) :
    Sends c (fun z ↦ τ * poles n X (tune τ D) z) (pushed c n X (tune τ D)) := by
  have u : ∀ᵐ z : ℂ ∂volume, ∀ i, z ≠ X i := ae_all_iff.mpr fun _ ↦ ae_different _
  have v : ∀ᵐ z : ℂ ∂volume, ∀ i, z ≠ -X i := ae_all_iff.mpr fun _ ↦ ae_different _
  filter_upwards [u,v,ae_different 0] with z a b l
  rw [poles,poles,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,pushed,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i m
  have k := Finset.mem_range.mp m
  have q : τ * tune τ D i = 2*X i*tune τ D (i+1) := by
    rw [tune,tune,s.slope i k,pow_succ]
    ring
  rw [← mul_div_assoc,← mul_div_assoc,q,s.step i k]
  exact atom_step _ _ l (a i) (b i)

public theorem tuned_local (d : ‖τ‖ ≤ 1) (p : 0 < r) :
    (∫ z in ball 0 r, ‖poles n X (tune τ D) z‖) ≤ 6*π*r^2*total n D := by
  let f := fun i z ↦ ‖D i / (z-X i)‖
  have v (i) (_ : i ∈ Finset.range n) : IntegrableOn (f i) (ball 0 r) :=
    (atom (X i) (D i) 0 r).norm
  have b : (∫ z in ball 0 r, ‖poles n X (tune τ D) z‖) ≤
      ∫ z in ball 0 r, ∑ i ∈ Finset.range n, f i z := by
    refine setIntegral_mono_on (poles_integrable n X _ r).norm (integrable_finsetSum _ v)
      measurableSet_ball (fun z _ ↦ (norm_sum_le _ _).trans ?_)
    apply Finset.sum_le_sum
    intro i m
    unfold f
    rw [norm_div,norm_div]
    exact div_le_div_of_nonneg_right (tuned_bound d D i) (norm_nonneg _)
  rw [integral_finsetSum _ v] at b
  rw [total,Finset.sum_range_succ',mul_add,Finset.mul_sum]
  apply b.trans
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum ?_) (by positivity)
  intro i m
  unfold f
  rw [s.slope i (Finset.mem_range.mp m)]
  exact atom_local _ _ p

end Orbit

end
end MandelbrotArea.Periods.Pushforward
