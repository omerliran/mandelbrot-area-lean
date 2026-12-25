module

public import MandelbrotArea.PlaneMotionSmooth
public import MandelbrotArea.CaptureDensity
public import MandelbrotArea.FatouOrbitJulia
public import MandelbrotArea.GeneralFilled
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Choose

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Rigidity of two motions agreeing on a single return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Motion

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
open Renorm Renorm.Julia

public lemma inverse_at (c : ℂ) (e : x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (quad c x) ∧ ∀ᶠ y in 𝓝 x, g (quad c y) = y := by
  have a : AnalyticAt ℂ (quad c) x := (analyticAt_id.pow 2).add analyticAt_const
  have b : deriv (quad c) x ≠ 0 := by
    have u : HasDerivAt (quad c) (2*x) x := by
      change HasDerivAt (fun z : ℂ ↦ z^2 + c) (2*x) x
      simpa using ((hasDerivAt_id' x).pow 2).add_const c
    rw [u.deriv]
    exact mul_ne_zero two_ne_zero e
  exact ⟨_,a.analyticAt_localInverse b,a.hasStrictDerivAt.eventually_left_inverse b⟩

/-- Pull an almost-everywhere assertion back through one quadratic step. -/
public lemma ae_quad (c : ℂ) {P : ℂ → Prop} (a : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ z ∂volume, P (quad c z) := by
  let S := {z | ¬ P z}
  let X := (quad c ⁻¹' S) \ {0}
  have k (x) (m : x ∈ X) : ∃ D ∈ 𝓝 x, volume (D ∩ X) = 0 := by
    obtain ⟨g,d,l⟩ := inverse_at c m.2
    let A := {z | AnalyticAt ℂ g z}
    have e : ContinuousAt (quad c) x := by unfold quad; fun_prop
    refine ⟨{z | g (quad c z) = z} ∩ quad c ⁻¹' A,
      inter_mem l (e.preimage_mem_nhds d.eventually_analyticAt),?_⟩
    have v : DifferentiableOn ℝ g (A ∩ S) :=
      fun _ t ↦ (t.1.differentiableAt.restrictScalars ℝ).differentiableWithinAt
    refine measure_mono_null ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume v
        (measure_mono_null inter_subset_right (ae_iff.mp a)))
    exact fun z h ↦ ⟨quad c z,⟨h.1.2,h.2.1⟩,h.1.1⟩
  choose! D b g using k
  obtain ⟨T,t,v,i⟩ := IsLindelof.of_coe.elim_nhds_subcover D b
  have w : volume (⋃ y ∈ T, D y ∩ X) = 0 :=
    (measure_biUnion_null_iff t).mpr (fun y j ↦ g _ (v _ j))
  refine ae_iff.mpr (measure_mono_null ?_ (measure_union_null (measure_singleton (0:ℂ)) w))
  intro y h
  by_cases b : y = 0
  · exact Or.inl b
  have m : y ∈ X := ⟨h,b⟩
  obtain ⟨z,q,r⟩ := mem_iUnion₂.mp (i m)
  exact Or.inr (mem_iUnion₂.mpr ⟨z,q,r,m⟩)

public lemma conformal_preimage (q : ∀ z, H (quad a z) = quad b (H z))
    (n : H x ≠ 0) (d : DifferentiableAt ℂ H (quad a x)) : DifferentiableAt ℂ H x := by
  obtain ⟨g,e,m⟩ := inverse_at b n
  rw [← q] at e
  have l : DifferentiableAt ℂ (quad a) x := by unfold quad; fun_prop
  refine (e.differentiableAt.comp x (d.comp x l)).congr_of_eventuallyEq ?_
  filter_upwards [H.continuous.continuousAt.eventually m] with y v
  rw [comp_apply,comp_apply,q,v]

/-- The trace assumption on just one little filled set propagates to
almost the whole plane for an all-repelling parameter. -/
public theorem saturated (s : QuadraticLike ((quad a)^[n]) U V)
    (j : (0:ℂ) ∈ filled ((quad a)^[n]) U) (p : 0 < n) (r : Repelling a)
    (q : ∀ z, H (quad a z) = quad b (H z))
    (u : ∀ z, z ∉ body a → DifferentiableAt ℂ H z)
    (k : ∀ᵐ z ∂volume, z ∈ filled ((quad a)^[n]) U → DifferentiableAt ℂ H z) :
    ∀ᵐ z ∂volume, DifferentiableAt ℂ H z := by
  have g (m : ℕ) : ∀ᵐ z ∂volume,
      (quad a)^[m] z ∈ filled ((quad a)^[n]) U → DifferentiableAt ℂ H z := by
    induction m with
    | zero => exact k
    | succ i ih =>
      have v : ∀ᵐ z : ℂ ∂volume, z ≠ H.symm 0 := ae_iff.mpr (by simp)
      filter_upwards [ae_quad a ih,v] with z d w
      rw [iterate_succ_apply]
      exact fun t ↦ conformal_preimage q (fun e ↦ w (H.injective
        (e.trans (H.apply_symm_apply _).symm))) (d t)
  have v := Capture.ae_captured s j p
  rw [← Recurrence.Fatou.filled_eq_frontier (Capture.parameter s j p) r] at v
  filter_upwards [v,ae_all_iff.mpr g] with z h t
  by_cases b : z ∈ body a
  · obtain ⟨m,i⟩ := h b
    exact t _ i
  exact u _ b

/-- Rigidity from agreement on the little filled set alone. No
differentiability on a neighborhood of that set is required. -/
public theorem captured_rigidity {h₁ h₂ : ℂ ≃ₜ ℂ}
    (s : QuadraticLike ((quad a)^[n]) U V)
    (j : (0:ℂ) ∈ filled ((quad a)^[n]) U) (p : 0 < n) (r : Repelling a)
    (h : Joined H) (m : ∀ z, ‖H z - z‖ ≤ B)
    (q : ∀ z, H (quad a z) = quad b (H z))
    (u : ∀ z, z ∉ body a → DifferentiableAt ℂ H z)
    (k : Joined h₂) (v : MapsTo H (filled ((quad a)^[n]) U) T)
    (e : ∀ z ∈ filled ((quad a)^[n]) U, h₂ (H z) = h₁ z)
    (d₁ : ∀ᵐ z ∂volume, z ∈ filled ((quad a)^[n]) U → DifferentiableAt ℂ h₁ z)
    (d₂ : ∀ᵐ z ∂volume, z ∈ T → DifferentiableAt ℂ h₂ z) :
    a = b :=
  h.parameter_eq m (saturated s j p r q u
    (h.conformal_trace k s.compact.measurableSet v e d₁ d₂)) q

end Motion
end
end MandelbrotArea.Periods.Parapuzzle
