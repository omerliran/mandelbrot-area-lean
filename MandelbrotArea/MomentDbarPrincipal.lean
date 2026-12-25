module

public import MandelbrotArea.MomentDbarLinear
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
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Classical conformality on the zero set of the Beltrami source
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace MomentDbar
open Motion
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
variable {p q : ℝ}
public theorem transform_db (a : Integrable f volume) (p₀ : 2 < p)
    (h : MemLp f (ENNReal.ofReal p) volume) (c : Continuous (transform f)) :
    ∀ᵐ x ∂volume, ∀ D, HasFDerivAt (transform f) D x → db D = f x := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average a.locallyIntegrable]
    with x t D d
  apply tendsto_nhds_unique (normalized_moment c d)
  refine (t.comp (Besicovitch.tendsto_filterAt volume x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r j
  have s : 0 < r := j
  dsimp only [comp_apply]
  rw [setAverage_eq,moment_transform a p₀ h s,Motion.area x s,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

/-- A translated principal solution coming from a motion, with source
vanishing almost everywhere on the selected set. -/
@[expose] public def PrincipalOn (H : ℂ ≃ₜ ℂ) (S : Set ℂ) : Prop :=
  Joined H ∧ ∃ (f : ℂ → ℂ) (p : ℝ) (b : ℂ), Integrable f volume ∧ 2 < p ∧
    MemLp f (ENNReal.ofReal p) volume ∧ (∀ᵐ z ∂volume, z ∈ S → f z = 0) ∧
      ∀ z, H z = z + transform f z + b

/-- It suffices to move the unnormalized solution. -/
public theorem principal_of_motion {P : ℂ → ℂ ≃ₜ ℂ}
    (s : 1 < R) (b₀ : ∀ z, P 0 z = z)
    (d : ∀ z, AnalyticOnNhd ℂ (fun t ↦ P t z) (ball (0:ℂ) R))
    (e : ∀ z, P 1 z = z + transform f z)
    (g : ∀ z, H z = P 1 z + b)
    (a : Integrable f volume) (p₀ : 2 < p) (h : MemLp f (ENNReal.ofReal p) volume)
    (t : ∀ᵐ z ∂volume, z ∈ S → f z = 0) : PrincipalOn H S := by
  refine ⟨?_,f,p,b,a,p₀,h,t,fun z ↦ by rw [g,e]⟩
  refine ⟨fun t z ↦ P t z + t*b,0,R,0,1,mem_ball_self (zero_lt_one.trans s),
    by simpa [mem_ball] using s,fun z u m ↦ (d z u m).add
      (analyticAt_id.mul analyticAt_const),?_,?_,?_⟩
  · exact fun t _ _ _ l ↦ (P t).injective (add_right_cancel l)
  · simp [b₀]
  · simp [g]

public theorem PrincipalOn.conformal (h : PrincipalOn H S) :
    ∀ᵐ z ∂volume, z ∈ S → DifferentiableAt ℂ H z := by
  obtain ⟨k,f,p,b,a,p₀,l,t,u⟩ := h
  have e : transform f = (fun z ↦ H z - b - z) := by
    ext z
    rw [u,add_sub_cancel_right,add_sub_cancel_left]
  have c : Continuous (transform f) := by
    rw [e]
    exact (H.continuous.sub continuous_const).sub continuous_id
  filter_upwards [k.differentiable,t,transform_db a p₀ l c] with z d j v m
  have i : DifferentiableAt ℝ (transform f) z := by
    rw [e]
    exact (d.sub_const _).sub differentiableAt_id
  have q := complex_of_zero i.hasFDerivAt ((v _ i.hasFDerivAt).trans (j m))
  have w : (H : ℂ → ℂ) = fun z ↦ z + transform f z + b := funext u
  rw [w]
  exact (differentiableAt_id.add q).add_const _

public theorem PrincipalOn.displacement (h : PrincipalOn H S) :
    ∃ C : ℝ, ∀ z, ‖H z - z‖ ≤ C := by
  obtain ⟨_,f,_,b,a,p₀,l,_,e⟩ := h
  obtain ⟨B,v⟩ := kernel_bound a p₀ l
  refine ⟨‖-(π:ℂ)⁻¹‖*B+‖b‖,fun z ↦ ?_⟩
  rw [e,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [transform,norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (v _).2)
    (norm_nonneg _)

end MomentDbar
end
end MandelbrotArea.Periods.Parapuzzle
