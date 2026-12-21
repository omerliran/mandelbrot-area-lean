module

public import MandelbrotArea.TraceTubeExterior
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Local uniform boundedness of the finite pullback measures
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

@[expose] public def box : Set (ℂ × ℂ) :=
  closedBall (0:ℂ) 4 ×ˢ closedBall (0:ℂ) 4

public lemma compact_box : IsCompact box :=
  (isCompact_closedBall ..).prod (isCompact_closedBall ..)

public lemma plane (n : ℕ) (c : ℂ) :
    (∫⁻ z, phase n c z) ≤ (2:ℝ≥0∞)^n * NNReal.pi := by
  have k : MeasurableSet {z | ‖(quad c)^[n] z‖ ≤ 1} :=
    measurableSet_le ((joint n).comp (continuous_const.prodMk continuous_id)).norm.measurable
      measurable_const
  have a : Valence ((quad c)^[n]) {z | ‖(quad c)^[n] z‖ ≤ 1} (2^n) :=
    fun w I H ↦ in_phase c n w I (fun z h ↦ ⟨mem_univ _,(H z h).2⟩)
  have v := area (fun x ↦ iterate_entire c n x (mem_univ _)) a k
    (measurableSet_closedBall (x:=(0:ℂ)) (ε:=1))
    (fun z h ↦ mem_closedBall_zero_iff.mpr h)
  rw [← setLIntegral_univ,phase_set,inter_univ]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Complex.volume_closedBall,
    ENNReal.ofReal_one,one_pow,one_mul] using v

public theorem box_bound (n : ℕ) :
    mass n box ≤ 32 * (NNReal.pi:ℝ≥0∞)^2 := by
  let S := closedBall (0:ℂ) 4
  have P : (∫⁻ x in box, uncurry (param n) x ∂volume.prod volume) ≤
      2^n * (NNReal.pi:ℝ≥0∞) * (ENNReal.ofReal 4^2 * NNReal.pi) := by
    rw [box,setLIntegral_prod _ (measurable_param n).aemeasurable]
    exact (setLIntegral_le_lintegral _ _).trans (whole n 4)
  have Q : (∫⁻ x in box, uncurry (phase n) x ∂volume.prod volume) ≤
      2^n * (NNReal.pi:ℝ≥0∞) * (ENNReal.ofReal 4^2 * NNReal.pi) := by
    rw [box,setLIntegral_prod _ (measurable_phase n).aemeasurable]
    apply le_trans (lintegral_mono (fun c ↦ (setLIntegral_le_lintegral S _).trans (plane n c)))
    rw [setLIntegral_const,Complex.volume_closedBall]
  rw [mass,withDensity_apply _ compact_box.measurableSet]
  simp only [field]
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_left (measurable_param n)]
  apply le_trans (mul_le_mul_right (add_le_add P Q) _)
  rw [mul_assoc,← mul_add,ENNReal.inv_mul_cancel_left (by positivity) (by finiteness),
    ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
