module

public import MandelbrotArea.PlaneMotionStepanov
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

/-!
# Transferring conformality from the hybrid charts on a filled set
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
public lemma Joined.ae_pull (h : Joined H) {P : ℂ → Prop} (e : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ z ∂volume, P (H z) := by
  apply ae_iff.mpr
  refine measure_mono_null ?_ ((h.symm.null_iff _).mpr (ae_iff.mp e))
  exact fun z m ↦ ⟨H z,m,H.symm_apply_apply _⟩

/-- An a.e. property restricted to the image can be used under the
motion without imposing measurability on the property. -/
public lemma Joined.ae_both (h : Joined H) :
    ∀ᵐ z ∂volume, DifferentiableAt ℝ H z ∧ DifferentiableAt ℝ H.symm (H z) :=
  h.differentiable.and (h.ae_pull h.symm.differentiable)

public lemma inverse_complex (j : DifferentiableAt ℝ H.symm (H x))
    (d : DifferentiableAt ℂ H x) : DifferentiableAt ℂ H.symm (H x) := by
  have g := d.hasDerivAt
  have p : deriv H x ≠ 0 := by
    intro l
    rw [l] at g
    have t := j.hasFDerivAt.comp x (g.hasFDerivAt.restrictScalars ℝ)
    have h : (H.symm ∘ H) = id := funext fun z ↦ H.symm_apply_apply z
    rw [h] at t
    have u := congrArg (fun A : ℂ →L[ℝ] ℂ ↦ A 1) (t.unique (hasFDerivAt_id _))
    simp at u
  have f : HasDerivAt H (deriv H x) (H.symm (H x)) := by rwa [H.symm_apply_apply]
  exact (HasDerivAt.of_local_left_inverse (H.symm.continuous.continuousAt) f p
    (Eventually.of_forall H.apply_symm_apply)).differentiableAt

public lemma complex_of_same (t : ThickAt S x) (m : x ∈ S) (h : EqOn f g S)
    (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ f x := by
  have e := same_deriv t m h a (b.restrictScalars ℝ)
  have d := a.hasFDerivAt
  rw [e,(b.hasFDerivAt.restrictScalars ℝ).fderiv] at d
  exact ⟨fderiv ℂ g x,hasFDerivAt_iff_isLittleO.mpr d.isLittleO⟩

/-- If a motion agrees on a set with a change between two genuine hybrid
charts, it is complex differentiable almost everywhere on that set.
The charts themselves need only be conformal almost everywhere there. -/
public theorem Joined.conformal_trace {h₁ h₂ : ℂ ≃ₜ ℂ} (h : Joined H) (k : Joined h₂)
    (m : MeasurableSet S) (v : MapsTo H S T)
    (e : ∀ z ∈ S, h₂ (H z) = h₁ z)
    (a : ∀ᵐ z ∂volume, z ∈ S → DifferentiableAt ℂ h₁ z)
    (b : ∀ᵐ z ∂volume, z ∈ T → DifferentiableAt ℂ h₂ z) :
    ∀ᵐ z ∂volume, z ∈ S → DifferentiableAt ℂ H z := by
  have l : EqOn H (h₂.symm ∘ h₁) S := by
    intro z w
    rw [comp_apply,← e z w,h₂.symm_apply_apply]
  filter_upwards [h.differentiable,h.ae_pull k.ae_both,h.ae_pull b,a,
    (ae_restrict_iff' m).mp (thick_ae S)] with x d i g f t s
  have q := inverse_complex i.2 (g (v s))
  rw [e _ s] at q
  exact complex_of_same (t s) s l d (q.comp x (f s))

end Motion
end
end MandelbrotArea.Periods.Parapuzzle
