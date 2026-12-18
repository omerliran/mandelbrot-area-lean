module

public import MandelbrotArea.PushBandLoss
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
# Retaining the transfer loss through any prescribed number of iterations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

@[expose] public def remain (c : ℂ) (m : ℕ) := (quad c)^[m] ⁻¹' ball (0:ℂ) 4
@[expose] public def gone (c : ℂ) (m : ℕ) := ball (0:ℂ) 4 \ remain c m

public lemma remain_measurable (c : ℂ) (m : ℕ) : MeasurableSet (remain c m) :=
  measurableSet_ball.preimage ((show Continuous (quad c) from continuous_iff_continuousAt.mpr
    fun z ↦ (quad_deriv c z).continuousAt).iterate m).measurable

public lemma gone_measurable (c : ℂ) (m : ℕ) : MeasurableSet (gone c m) :=
  measurableSet_ball.diff (remain_measurable c m)

public lemma remain_step (c : ℂ) (m : ℕ) : remain c (m+1) = quad c ⁻¹' remain c m := by
  rw [remain,iterate_succ,preimage_comp];rfl

public lemma remain_subset (j : ‖c‖ ≤ 2) (m : ℕ) : remain c m ⊆ ball 0 4 := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [remain_step]
    intro z d
    rcases halves z with t|t
    · exact central j ⟨t,ih d⟩
    have : -z ∈ ball (0:ℂ) 4 := central j ⟨t,by
      change quad c (-z) ∈ ball (0:ℂ) 4
      rw [quad,neg_sq]
      exact ih d⟩
    simpa using this

public lemma pre_subset (j : ‖c‖ ≤ 2) (e : S ⊆ ball 0 4) : quad c ⁻¹' S ⊆ ball 0 4 :=
  (preimage_mono e).trans (remain_subset j 1)

public lemma quad_cont (c : ℂ) : Continuous (quad c) :=
  continuous_iff_continuousAt.mpr fun z ↦ (quad_deriv c z).continuousAt

public theorem selected_mass_on (j : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4))
    (aS : MeasurableSet S) (bS : S ⊆ ball 0 4) :
    (∫ z in S, ‖G z‖) ≤ ∫ z in quad c ⁻¹' S, ‖H z‖ := by
  have aT := aS.preimage (quad_cont c).measurable
  have bT := pre_subset j bS
  have a : IntegrableOn (fun z ↦ ‖G z‖) (S) := (v.mono_set bS).norm
  have b : IntegrableOn (fun z ↦ ‖H z‖) (quad c ⁻¹' S) := (u.mono_set bT).norm
  have l : ∀ z : ℂ, 0 ≤ (quad c ⁻¹' S).indicator (fun z ↦ ‖H z‖) z :=
    fun _ ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
  have k : ∀ᵐ z : ℂ ∂volume,
      ‖(2*z)^2‖ * (S).indicator (fun z ↦ ‖G z‖) (quad c z) ≤
      (quad c ⁻¹' S).indicator (fun z ↦ ‖H z‖) z +
      (quad c ⁻¹' S).indicator (fun z ↦ ‖H z‖) (-z) := by
    filter_upwards [s] with z q
    by_cases e : quad c z ∈ S
    · have w : z ∈ quad c ⁻¹' S := e
      have y : -z ∈ quad c ⁻¹' S := by
        rw [mem_preimage,quad,neg_sq]; exact e
      rw [indicator_of_mem e,indicator_of_mem w,indicator_of_mem y,← norm_mul,← q]
      exact norm_add_le _ _
    rw [indicator_of_notMem e,mul_zero]
    exact add_nonneg (l _) (l _)
  have d := compare j
    ((a.integrable_indicator aS).integrableOn)
    ((b.integrable_indicator aT).integrableOn) l k
  rwa [setIntegral_indicator aS,
    setIntegral_indicator aT,inter_eq_right.mpr bS,
    inter_eq_right.mpr bT] at d

public theorem selected_mass (j : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4)) (m : ℕ) :
    (∫ z in remain c m, ‖G z‖) ≤ ∫ z in remain c (m+1), ‖H z‖ := by
  rw [remain_step]
  exact selected_mass_on j s u v (remain_measurable c m) (remain_subset j m)

end
end MandelbrotArea.Periods.Pushforward
