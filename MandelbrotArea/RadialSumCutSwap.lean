module

public import MandelbrotArea.RadialSumCutIntegrability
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
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Exchanging a Cauchy winding integral and a disk cut
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

@[expose] public def trace (f g : ℂ → ℂ) (w c : ℂ) := f w * (g w - c)⁻¹

@[expose] public def strip (f g : ℂ → ℂ) (θ : ℝ) (c : ℂ) :=
  trace f g (circleMap 0 1 θ) c

public lemma product_integral (r : ℝ)
    (h : ContinuousOn f (Metric.sphere 0 1)) (e : ContinuousOn g (Metric.sphere 0 1)) :
    Integrable (uncurry (strip f g))
      ((volume.restrict (Ioc 0 (2*π))).prod (volume.restrict (ball 0 r))) := by
  let W := circleMap (0:ℂ) 1
  have u (θ : ℝ) : W θ ∈ Metric.sphere 0 1 := by simp [W]
  have a := h.comp_continuous (continuous_circleMap _ _) u
  have b := e.comp_continuous (continuous_circleMap _ _) u
  have m : Measurable (uncurry (strip f g)) :=
    ((a.comp continuous_fst).measurable).mul
      (((b.comp continuous_fst).sub continuous_snd).measurable.inv)
  obtain ⟨M,d⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn e
  have l (θ : ℝ) := kernel_bound r (d (W θ) (u θ))
  rw [integrable_prod_iff m.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun θ ↦ (l θ).1.integrable.const_mul (f (W θ)),?_⟩
  have c : Continuous (fun θ ↦ ‖f (W θ)‖ * ceiling (r+M)) :=
    a.norm.mul continuous_const
  refine (c.intervalIntegrable _ _).1.integrable.mono'
    m.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  simp only [uncurry,strip,trace,norm_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (l θ).2 (norm_nonneg _)

public theorem swap (r : ℝ)
    (h : ContinuousOn f (Metric.sphere 0 1)) (e : ContinuousOn g (Metric.sphere 0 1)) :
    circleAverage (fun w ↦ ∫ c in ball 0 r, trace f g w c) 0 1 =
      ∫ c in ball 0 r, circleAverage (fun w ↦ trace f g w c) 0 1 := by
  simp only [Real.circleAverage,intervalIntegral.integral_of_le
    (show (0:ℝ) ≤ 2*π by positivity),integral_smul]
  exact congrArg ((2*π)⁻¹ • ·) (integral_integral_swap (product_integral r h e))

public lemma rotate (r : ℝ) (h : ‖w‖=1) (f : ℂ → ℂ) :
    (∫ c in ball 0 r, f (w*c)) = ∫ c in ball 0 r, f c := by
  let s : Circle := ⟨w,mem_sphere_zero_iff_norm.mpr h⟩
  have d := ((rotation s).measurePreserving.restrict_preimage
    (s:=ball 0 r) measurableSet_ball).integral_comp
    (rotation s).toHomeomorph.measurableEmbedding f
  have b : (rotation s) ⁻¹' ball 0 r = ball 0 r := by
    ext z
    rw [mem_preimage,mem_ball_zero_iff,mem_ball_zero_iff,(rotation s).norm_map]
  rw [b] at d
  exact d

public lemma spin (r : ℝ) (h : ‖w‖=1) (z : ℂ) :
    (∫ c in ball 0 r, w*(w*z-c)⁻¹) = ∫ c in ball 0 r, (z-c)⁻¹ := by
  rw [← rotate r h (fun c ↦ w*(w*z-c)⁻¹)]
  refine setIntegral_congr_fun measurableSet_ball (fun c _ ↦ ?_)
  rw [←mul_sub,mul_inv,←mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mp
    (by rw [h];exact one_ne_zero)),one_mul]

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
