module

public import MandelbrotArea.SurgeryRadialBase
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
# Complex derivatives of the radial polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

public lemma stretch_derivative (m : ℕ) (z u : ℂ) :
    fderiv ℝ (stretch m) z u =
      ((m+1:ℂ)*z^m*(conj z)^m)*u +
      ((m:ℂ)*z^(m+1)*(conj z)^(m-1))*conj u := by
  have a := ((hasFDerivAt_id (𝕜:=ℝ) z).pow (m+1)).fun_mul
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x:=z) |>.pow m)
  have e := congrArg (fun D : PlaneMap ↦ D u) a.fderiv
  change fderiv ℝ (stretch m) z u = _ at e
  rw [e]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,
    nsmul_eq_mul,smul_eq_mul,id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

public lemma stretch_parts (m : ℕ) (z : ℂ) :
    dz (fderiv ℝ (stretch m) z) = (m+1:ℂ)*z^m*(conj z)^m ∧
    db (fderiv ℝ (stretch m) z) = (m:ℂ)*z^(m+1)*(conj z)^(m-1) := by
  simp only [dz,db,stretch_derivative,map_one,Complex.conj_I]
  generalize ((m:ℂ)+1)*z^m*(conj z)^m = u
  generalize (m:ℂ)*z^(m+1)*(conj z)^(m-1) = v
  constructor
  · linear_combination ((v-u)/2) * Complex.I_sq
  · linear_combination ((u-v)/2) * Complex.I_sq
end Copies
end
end MandelbrotArea.Periods.Surgery
