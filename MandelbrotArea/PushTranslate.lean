module

public import MandelbrotArea.PushRadial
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Translations and reflection in planar integrals
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

public lemma translated (a : ℂ) (r : ℝ) :
    (fun z ↦ z-a) ⁻¹' ball (0:ℂ) r = ball a r := by
  ext z
  simp [dist_eq_norm]

public lemma shifted (a : ℂ) (r : ℝ) (f : ℂ → ℝ) :
    (∫ z in ball a r, f (z-a)) = ∫ z in ball 0 r, f z := by
  rw [← translated a r]
  exact (measurePreserving_sub_right volume a).setIntegral_preimage_emb
    (MeasurableEquiv.subRight a).measurableEmbedding f _

public lemma shift_integrable (a : ℂ) (u : IntegrableOn f (ball 0 r)) :
    IntegrableOn (fun z ↦ f (z-a)) (ball a r) := by
  rw [← translated a r]
  exact ((measurePreserving_sub_right volume a).integrableOn_comp_preimage
    (MeasurableEquiv.subRight a).measurableEmbedding).mpr u

public lemma reflected (f : ℂ → ℝ) (r : ℝ) :
    (∫ z in ball 0 r, f (-z)) = ∫ z in ball 0 r, f z := by
  have u : Neg.neg ⁻¹' ball (0:ℂ) r = ball 0 r := by ext; simp
  conv_lhs => rw [← u]
  exact (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℂ).measurableEmbedding f _

public lemma reflect_integrable (u : IntegrableOn f (ball 0 r)) :
    IntegrableOn (fun z ↦ f (-z)) (ball 0 r) := by
  rw [← show Neg.neg ⁻¹' ball (0:ℂ) r = ball 0 r by ext; simp]
  exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℂ).measurableEmbedding).mpr u

public lemma pole_integrable (a b : ℂ) (R : ℝ) :
    IntegrableOn (fun z ↦ ‖z-a‖⁻¹) (ball b R) := by
  apply (shift_integrable a (pole_integrable₀ (R + dist b a))).mono_set
  intro z t
  exact mem_ball.mpr ((dist_triangle z b a).trans_lt
    (add_lt_add_left (mem_ball.mp t) _))

public lemma pole_mass (a : ℂ) (p : 0 ≤ r) :
    (∫ z in ball a r, ‖z-a‖⁻¹) = 2*π*r :=
  (shifted a r (fun z ↦ ‖z‖⁻¹)).trans (pole_mass₀ p)

end
end MandelbrotArea.Periods.Pushforward
