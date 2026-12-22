module

public import MandelbrotArea.SurgeryCircuitJetReal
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
# Radial integration of a Fourier coefficient bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitJet
open Real (circleAverage)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public theorem integrate (s : Continuous U) (p : 0 < R)
    (h : ∀ t : ℝ, 0 < t → t < R → A * (t/R)^j ≤ 2*circleAverage U c t) :
    R^2*π*A ≤ ((j:ℝ)+2)*(∫ z in ball c R, U z) := by
  have w : Continuous (circleAverage U c) := Real.Continuous.circleAverage s
  let f := fun t ↦ t * (2*π*circleAverage U c t)
  have g : Continuous f := by unfold f; fun_prop
  let v := fun t : ℝ ↦ (π*A/R^j)*t^(j+1)
  have a : Continuous v := by unfold v; fun_prop
  have b : (∫ t in (0:ℝ)..R, v t) ≤ ∫ t in (0:ℝ)..R, f t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo p.le (a.intervalIntegrable _ _)
      (g.intervalIntegrable _ _)
    intro x u
    have e := mul_le_mul_of_nonneg_left (h x u.1 u.2)
      (mul_pos u.1 Real.pi_pos).le
    rw [div_pow] at e
    unfold v f
    convert e using 1 <;> ring
  rw [disk c R s,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le p.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity))
  unfold v
  rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega),sub_zero,
    Nat.cast_add,Nat.cast_one,show (j:ℝ)+1+1 = j+2 by ring]
  exact le_of_eq (by field_simp; ring)

public lemma rescale (U : ℂ → ℝ) (c : ℂ) (R t : ℝ) (p : 0 < R) :
    circleAverage (fun z ↦ U (c + R * ((t/R:ℝ) * z))) 0 1 = circleAverage U c t := by
  have a : (R:ℂ)*((t/R:ℝ):ℂ) = t := by
    rw [Complex.ofReal_div,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
  simp only [Real.circleAverage,Complex.ofReal_one,one_mul,← mul_assoc,
    a,circleMap,zero_add]
end CircuitJet

end
end MandelbrotArea.Periods.Surgery
