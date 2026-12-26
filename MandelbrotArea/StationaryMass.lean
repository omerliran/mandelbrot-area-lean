module

public import MandelbrotArea.StationaryHoles
public import MandelbrotArea.StationaryExcess
public import MandelbrotArea.StationaryTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A period-independent bound on mass created by the inverse branches
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t u ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}

private lemma area (x : ℂ) (p : 0 < r) :
    volume.real (ball x r) = r^2 * π := by
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal p.le,ENNReal.coe_toReal,NNReal.coe_real_pi]

/-- Thin annuli at a double pole have mass bounded independently of
their inner radius. -/
public theorem annulus {a : ℝ} (p : 0 < a) (m : 1 < M)
    (u : IntegrableOn Q A) (ma : MeasurableSet A)
    (sub : A ⊆ ball x (a*M^2) \ ball x a)
    (g : ∀ z ∈ A, ‖Q z‖ * dist z x ^ 2 ≤ 2) :
    (∫ z in A, ‖Q z‖) ≤ 2*π*(M^4-1) := by
  have le : a ≤ a*M^2 := le_mul_of_one_le_right p.le (one_le_pow₀ m.le)
  have finite : volume A ≠ ⊤ :=
    measure_ne_top_of_subset (sub.trans sdiff_subset) measure_ball_ne_top
  have b : IntegrableOn (fun _ : ℂ ↦ 2/a^2) A := integrableOn_const finite
  have i : volume.real A ≤ (a*M^2)^2*π - a^2*π := by
    have d := measureReal_mono (μ := volume) sub
      (measure_ne_top_of_subset sdiff_subset measure_ball_ne_top)
    rwa [measureReal_sdiff (ball_subset_ball le) measurableSet_ball,
      area x (p.trans_le le),area x p] at d
  calc
    _ ≤ ∫ _ in A, 2/a^2 := by
      apply setIntegral_mono_on u.norm b ma
      intro z v
      have l : a ≤ dist z x := not_lt.mp fun y ↦ (sub v).2 (mem_ball.mpr y)
      exact (le_div_iff₀ (sq_pos_of_pos p)).mpr
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le l 2) (norm_nonneg _)).trans (g _ v))
    _ = volume.real A * (2/a^2) := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ((a*M^2)^2*π - a^2*π) * (2/a^2) := mul_le_mul_of_nonneg_right i (by positivity)
    _ = _ := by field_simp

private lemma extra (ma : MeasurableSet A) (mb : MeasurableSet B)
    (u : IntegrableOn Q A) (v : IntegrableOn Q B) :
    (∫ x in A, ‖Q x‖) - (∫ x in B, ‖Q x‖) ≤ ∫ x in A \ B, ‖Q x‖ := by
  have i : A \ B = A \ (A ∩ B) := by ext; simp
  rw [i,setIntegral_sdiff (ma.inter mb) u.norm inter_subset_left]
  exact sub_le_sub_left (setIntegral_mono_set v.norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ m ↦ m.2)) _

/-- A bound for the total triangle defect on any compact set whose
forward image misses the cycle. No bound on the parameter or period
enters the estimate. -/
public theorem loss_bound (e : ExactMark c z (n+1)) (h : 1 < ‖mulAt c z (n+1)‖)
    (b : ℕ → ℂ) (eq : Q = differential (n+1) (point c z) b)
    (s : Pushforward.Sends c Q Q) (k : IsCompact K)
    (avoid : ∀ i < n+1, point c z i ∉ quad c '' K) :
    IntegrableOn (loss Q) K ∧
      (∫ y in K, loss Q y) ≤ 4*π*(‖mulAt c z (n+1)‖^4-1) := by
  subst Q
  have co : Continuous (quad c) :=
    continuous_iff_continuousAt.mpr fun y ↦ (quad_deriv _ _).continuousAt
  obtain ⟨R,p,w⟩ := last_pole e b
  obtain ⟨T,a,ap,l,inc,t,v,f,g,sub⟩ := holes e h (k.image co) avoid R p
  have small : K ⊆ quad c ⁻¹' T := fun y u ↦ inc (mem_image_of_mem _ u)
  have i := integrable b t f
  have j := integrable b v g
  obtain ⟨u,d⟩ := excess s t.measurableSet i j
  have m := annulus ap h (j.mono_set sdiff_subset)
    (v.measurableSet.diff t.measurableSet) sub (by
      intro x hx
      have low : a ≤ dist x (point c z n) := not_lt.mp fun y ↦ (sub hx).2 (mem_ball.mpr y)
      exact w x (ap.trans_le low) ((mem_ball.mp (sub hx).1).trans l))
  refine ⟨u.mono_set small,?_⟩
  refine le_trans (setIntegral_mono_set u (Eventually.of_forall (loss_nn _))
    (Eventually.of_forall fun _ a ↦ small a)) ?_
  rw [d]
  have bnd := (extra v.measurableSet t.measurableSet j i).trans m
  linarith only [bnd]

end
end MandelbrotArea.Periods.Stationary
