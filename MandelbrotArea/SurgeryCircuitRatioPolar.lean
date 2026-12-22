module

public import MandelbrotArea.SurgeryCircuitRatioLeading
public import MandelbrotArea.DistortionMean
public import MandelbrotArea.PushBandPolar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Integrating circle means over a disk in the parameter plane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitRatio
open Real (circleAverage)
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public lemma angle (U : ℂ → ℝ) (c : ℂ) (t : ℝ) :
    (∫ v in Ioo (-π) π, U (circleMap c t v)) = (2*π) * circleAverage U c t := by
  rw [Real.circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun v ↦ U (circleMap c t v)),zero_add,
    show 2*π+-π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo,
    smul_eq_mul,mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0)]

public theorem polar_zero (R : ℝ) (h : Continuous U) :
    (∫ z in ball (0:ℂ) R, U z) =
      ∫ r in Ioo (0:ℝ) R, r * (2*π*circleAverage U 0 r) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * U (circleMap 0 p.1 p.2)
  have a : Continuous f := by
    unfold f
    simp only [circleMap_zero]
    fun_prop
  have b := (a.continuousOn.integrableOn_compact
    ((isCompact_Icc (a:=(0:ℝ)) (b:=R)).prod (isCompact_Icc (a:= -π) (b:=π)))
    (μ:=volume.prod volume)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator measurableSet_ball,← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have v : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p.1 • (ball (0:ℂ) R).indicator U (Complex.polarCoord.symm p) =
        (Ioo 0 R ×ˢ univ).indicator f p := by
    intro p m
    have l : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      simp [circleMap_zero,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    have j : 0 < p.1 := m.1
    simp only [l,f,indicator,mem_ball_zero_iff,norm_circleMap_zero,abs_of_pos j,
      mem_prod,mem_univ,and_true,mem_Ioo,j,true_and,smul_eq_mul]
    split <;> simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) v,
    setIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  have eq : Ioi (0:ℝ) ×ˢ Ioo (-π) π ∩ Ioo 0 R ×ˢ univ = Ioo 0 R ×ˢ Ioo (-π) π := by
    ext ⟨r,t⟩; simp; grind
  rw [eq,Measure.volume_eq_prod,setIntegral_prod f b]
  simp only [f,integral_const_mul,angle]
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
