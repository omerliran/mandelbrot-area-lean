module

public import MandelbrotArea.RadialSumProtection
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!
# A polynomial average over a unit disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Stationary

open scoped Pointwise
variable {φ ψ : ℂ → ℝ} {t d : ℝ}

/-- Average over a disk scaled by the noise level. -/
@[expose] public def mean (a : ℂ) (t : ℝ) (φ : ℂ → ℝ) :=
  π⁻¹ * ∫ u in closedBall (0:ℂ) 1, φ (a+t • u)

public lemma disk_mass (a : ℂ) (p : 0 ≤ t) :
    volume.real (closedBall a t) = π*t^2 := by
  rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.coe_toReal,NNReal.coe_real_pi,ENNReal.toReal_ofReal p,mul_comm]

public lemma translate_disk (a : ℂ) (t : ℝ) :
    (fun x ↦ a+x) '' closedBall 0 t = closedBall a t := by
  ext x
  constructor
  · rintro ⟨u,e,rfl⟩
    simpa [mem_closedBall,dist_eq_norm] using e
  · intro e
    exact ⟨x-a,mem_closedBall_zero_iff.mpr (by rwa [mem_closedBall,dist_eq_norm] at e),
      add_sub_cancel _ _⟩

public theorem disk_mean (p : 0 < t) :
    mean a t φ = (π*t^2)⁻¹ * ∫ w in closedBall a t, φ w := by
  have e : MeasurableEmbedding (fun u ↦ a+u) := (MeasurableEquiv.addLeft a).measurableEmbedding
  have j := (measurePreserving_add_left volume a).setIntegral_image_emb e φ (closedBall 0 t)
  rw [translate_disk] at j
  have k := Measure.setIntegral_comp_smul_of_pos volume (fun w ↦ φ (a+w))
    (closedBall (0:ℂ) 1) p
  rw [smul_closedBall _ _ zero_le_one,smul_zero,Real.norm_of_nonneg p.le,mul_one,
    Complex.finrank_real_complex,smul_eq_mul] at k
  rw [mean,k,j]
  ring

public lemma inside_shift {u : ℂ} (e : u ∈ closedBall (0:ℂ) 1) (p : 0 ≤ t) :
    a+t • u ∈ closedBall a t := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg p]
  exact mul_le_of_le_one_right p (mem_closedBall_zero_iff.mp e)

public lemma continuous_mean {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    [LocallyCompactSpace α] {x : α → ℂ} {y : α → ℝ} {F : α → ℂ → ℝ}
    (u : Continuous x) (v : Continuous y) (h : Continuous (uncurry F)) :
    Continuous (fun a ↦ mean (x a) (y a) (F a)) := by
  unfold mean
  refine continuous_const.mul (continuous_parametric_integral_of_continuous ?_
    (isCompact_closedBall _ _))
  exact h.comp (show Continuous (fun z : α × ℂ ↦ (z.1,x z.1 + y z.1 • z.2)) by fun_prop)

public lemma mean_cont (h : Continuous φ) (t : ℝ) :
    Continuous (fun z ↦ mean z t φ) :=
  continuous_mean continuous_id continuous_const (h.comp continuous_snd)

public lemma noise_integral (h : Continuous φ) (a : ℂ) (t : ℝ) :
    IntegrableOn (fun u ↦ φ (a+t • u)) (closedBall (0:ℂ) 1) volume :=
  (show Continuous (fun u ↦ φ (a+t • u)) by fun_prop).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

public lemma mean_const (a : ℂ) (t x : ℝ) : mean a t (fun _ ↦ x) = x := by
  rw [mean,setIntegral_const,disk_mass _ zero_le_one,smul_eq_mul]
  field_simp

public lemma mean_add (h : Continuous φ) (k : Continuous ψ) :
    mean a t (fun z ↦ φ z + ψ z) = mean a t φ + mean a t ψ := by
  rw [mean,integral_add (noise_integral h _ _) (noise_integral k _ _),mul_add]
  rfl

public lemma mean_sub (h : Continuous φ) (k : Continuous ψ) :
    mean a t (fun z ↦ φ z - ψ z) = mean a t φ - mean a t ψ := by
  rw [mean,integral_sub (noise_integral h _ _) (noise_integral k _ _),mul_sub]
  rfl

public lemma mean_mono (h : Continuous φ) (k : Continuous ψ)
    (a : ℂ) (p : 0 ≤ t) (l : ∀ z ∈ closedBall a t, φ z ≤ ψ z) :
    mean a t φ ≤ mean a t ψ := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
  exact setIntegral_mono_on (noise_integral h _ _) (noise_integral k _ _)
    measurableSet_closedBall (fun u e ↦ l _ (inside_shift e p))

end Stationary

end
end MandelbrotArea.Periods.RadialSum
