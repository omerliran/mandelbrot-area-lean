module

public import MandelbrotArea.PushSurvive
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
# The loss on a last visit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

@[expose] public def hits (c : ℂ) (U : Set ℂ) : Set ℂ := ⋃ i : ℕ, (quad c)^[i] ⁻¹' U

public lemma hits_measurable (a : MeasurableSet U) (c : ℂ) : MeasurableSet (hits c U) :=
  MeasurableSet.iUnion fun i ↦ a.preimage ((quad_cont c).iterate i).measurable

public lemma hits_small (j : ‖c‖ ≤ 2) (b : U ⊆ ball 0 4) : hits c U ⊆ ball 0 4 :=
  iUnion_subset fun i ↦ (preimage_mono b).trans (remain_subset j i)

public lemma hits_here (c : ℂ) (U : Set ℂ) : U ⊆ hits c U :=
  fun _ e ↦ mem_iUnion.mpr ⟨0,e⟩

public lemma hits_back (c : ℂ) (U : Set ℂ) : quad c ⁻¹' hits c U ⊆ hits c U := by
  intro z e
  obtain ⟨i,h⟩ := mem_iUnion.mp (show quad c z ∈ hits c U from e)
  exact mem_iUnion.mpr ⟨i+1,h⟩

public theorem last_visit (j : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4))
    (a : MeasurableSet U) (b : U ⊆ ball 0 4) :
    (∫ z in U \ quad c ⁻¹' hits c U, ‖H z‖) ≤ ∫ z in hits c U, ‖H z - G z‖ := by
  have d := hits_measurable a c
  have e := hits_small j b
  have u' := u.mono_set e
  have v' := v.mono_set e
  refine le_trans (setIntegral_mono_set (s:=U \ quad c ⁻¹' hits c U)
    (t:=hits c U \ quad c ⁻¹' hits c U) (u'.mono_set sdiff_subset).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ h ↦ ⟨hits_here c U h.1,h.2⟩)) ?_
  rw [setIntegral_sdiff (d.preimage (quad_cont c).measurable) u'.norm (hits_back c U)]
  have k := setIntegral_mono_on (u'.norm.sub v'.norm) (u'.sub v').norm d
    (fun _ _ ↦ norm_sub_norm_le _ _)
  change (∫ z in hits c U, ‖H z‖ - ‖G z‖) ≤ ∫ z in hits c U, ‖H z - G z‖ at k
  rw [integral_sub u'.norm v'.norm] at k
  exact le_trans (sub_le_sub_left (selected_mass_on j s u v d e) _) k

public theorem no_return_mass (j : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4))
    (a : MeasurableSet U) (b : U ⊆ ball 0 4)
    (w : ∀ x ∈ U, ∀ i : ℕ, 0 < i → (quad c)^[i] x ∉ U) :
    (∫ z in U, ‖H z‖) ≤ ∫ z in hits c U, ‖H z - G z‖ := by
  have h : U \ quad c ⁻¹' hits c U = U := by
    refine Subset.antisymm sdiff_subset fun z e ↦ ⟨e,fun h ↦ ?_⟩
    obtain ⟨i,k⟩ := mem_iUnion.mp (show quad c z ∈ hits c U from h)
    exact w z e (i+1) (Nat.succ_pos _) k
  have q := last_visit j s u v a b
  rwa [h] at q

end
end MandelbrotArea.Periods.Pushforward
