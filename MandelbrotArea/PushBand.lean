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

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Retaining the part of the mass that has escaped after one iterate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

@[expose] public def band := {z : ℂ | ‖z‖ ∈ Ioo (3:ℝ) 4}

public lemma band_measurable : MeasurableSet band :=
  measurableSet_Ioo.preimage continuous_norm.measurable

public lemma band_subset : band ⊆ ball 0 4 := fun _ h ↦ mem_ball_zero_iff.mpr h.2

public lemma short_source (h : ‖c‖ ≤ 2) : source c ⊆ ball 0 3 := by
  intro z l
  have v := mem_ball_zero_iff.mp l.2
  have a := norm_sub_le (quad c z) c
  rw [quad,add_sub_cancel_right,norm_pow] at a
  rw [mem_ball_zero_iff]
  unfold quad at *
  nlinarith

public lemma short_joined (h : ‖c‖ ≤ 2) (v : IntegrableOn g (ball 0 4)) (p : ∀ z, 0 ≤ g z) :
    (∫ z in source c, g z + g (-z)) ≤ ∫ z in ball 0 3, g z := by
  have b := (reflect_integrable v).mono_set (central h)
  have l : Neg.neg ⁻¹' source c ⊆ ball 0 3 := by
    intro z e
    have x := short_source h (show -z ∈ source c from e)
    simpa using x
  have j := v.mono_set (ball_subset_ball (by norm_num : (3:ℝ) ≤ 4))
  have y := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℂ).measurableEmbedding (fun z ↦ g (-z)) (source c)
  simp only [neg_neg] at y
  rw [integral_add (v.mono_set (central h)) b,← y,← setIntegral_union₀ (disjoint c)
    ((measurable c).preimage measurable_neg).nullMeasurableSet
    (v.mono_set (central h)) (j.mono_set l)]
  exact setIntegral_mono_set j (Eventually.of_forall p)
    (Eventually.of_forall fun _ a ↦ union_subset (short_source h) l a)

public lemma band_mass (h : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4)) :
    (∫ z in band, ‖H z‖) ≤ ∫ z in ball (0:ℂ) 4, ‖H z - G z‖ := by
  have y : IntegrableOn (fun z ↦ ‖H z‖) (ball 0 4) := u.norm
  have a : (∫ z in ball (0:ℂ) 4, ‖G z‖) ≤ ∫ z in ball (0:ℂ) 3, ‖H z‖ := by
    obtain ⟨m,e⟩ := jacobian c v.norm
    rw [← e]
    apply le_trans _ (short_joined h u.norm (fun _ ↦ norm_nonneg _))
    apply setIntegral_mono_ae_restrict m
      ((y.add (reflect_integrable y)).mono_set (central h))
    apply ae_restrict_of_ae
    filter_upwards [s] with z t
    rw [← norm_mul,← t];exact norm_add_le _ _
  have p := ball_subset_ball (x:=(0:ℂ)) (by norm_num : (3:ℝ) ≤ 4)
  have e : Disjoint (ball (0:ℂ) 3) band := disjoint_left.mpr fun _ b q ↦
    (mem_ball_zero_iff.mp b).not_ge q.1.le
  have b := setIntegral_mono_set u.norm (Eventually.of_forall (fun _ ↦ norm_nonneg _))
    (Eventually.of_forall fun _ b ↦ union_subset p band_subset b)
  rw [setIntegral_union e band_measurable (y.mono_set p) (y.mono_set band_subset)] at b
  have t : (∫ z in ball (0:ℂ) 4, ‖H z‖ - ‖G z‖) ≤ ∫ z in ball (0:ℂ) 4, ‖H z-G z‖ :=
    setIntegral_mono_on (u.norm.sub v.norm) (u.sub v).norm measurableSet_ball
      (fun _ _ ↦ norm_sub_norm_le _ _)
  rw [integral_sub u.norm v.norm] at t
  linarith

end
end MandelbrotArea.Periods.Pushforward
