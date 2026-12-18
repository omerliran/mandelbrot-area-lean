module

public import MandelbrotArea.PushSheet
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
# Integral comparison for paired branches of a quadratic map
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

public lemma joined (h : ‖c‖ ≤ 2) (v : IntegrableOn g (ball 0 4)) (p : ∀ z, 0 ≤ g z) :
    (∫ z in source c, g z + g (-z)) ≤ ∫ z in ball 0 4, g z := by
  have t := v.mono_set (central h)
  have b := (reflect_integrable v).mono_set (central h)
  have l : Neg.neg ⁻¹' source c ⊆ ball 0 4 := by
    intro z e
    have x := central h (show -z ∈ source c from e)
    simpa using x
  have y := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℂ).measurableEmbedding (fun z ↦ g (-z)) (source c)
  simp only [neg_neg] at y
  rw [integral_add t b,← y,← setIntegral_union₀ (disjoint c)
    ((measurable c).preimage measurable_neg).nullMeasurableSet t (v.mono_set l)]
  exact setIntegral_mono_set v (Eventually.of_forall p)
    (Eventually.of_forall fun _ a ↦ union_subset (central h) l a)

public theorem compare (h : ‖c‖ ≤ 2) (u : IntegrableOn f (ball 0 4))
    (v : IntegrableOn g (ball 0 4)) (p : ∀ z, 0 ≤ g z)
    (b : ∀ᵐ z : ℂ ∂volume, ‖(2*z)^2‖ * f (quad c z) ≤ g z + g (-z)) :
    (∫ z in ball 0 4, f z) ≤ ∫ z in ball 0 4, g z := by
  obtain ⟨a,w⟩ := jacobian c u
  rw [← w]
  refine le_trans ?_ (joined h v p)
  exact setIntegral_mono_ae_restrict a ((v.add (reflect_integrable v)).mono_set (central h))
    (ae_restrict_of_ae b)

public lemma pair_cost (u v a : ℂ) :
    ‖(u+a)+(v-a)‖ ≤
      (‖u+a‖ - (‖a‖-2*‖u‖)) + (‖v-a‖ - (‖a‖-2*‖v‖)) := by
  have e := norm_sub_norm_le a v
  rw [norm_sub_rev] at e
  rw [show u+a+(v-a) = u+v by ring]
  have k := norm_sub_norm_le a (-u)
  rw [norm_neg,sub_neg_eq_add,add_comm a u] at k
  linarith only [norm_add_le u v,e,k]

end
end MandelbrotArea.Periods.Pushforward
