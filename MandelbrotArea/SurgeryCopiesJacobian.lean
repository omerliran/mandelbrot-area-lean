module

public import MandelbrotArea.SurgeryAffine
public import MandelbrotArea.DistortionCoverage
public import MandelbrotArea.CenterSeries
public import MandelbrotArea.ArcCoverage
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
# Deriving the operator norm and Jacobian from complex derivatives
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

/-- Complex-linear part of a real differential. -/
@[expose] public def dz (D : PlaneMap) := (D 1 - I*D I)/2
/-- Coefficient of complex conjugation. -/
@[expose] public def db (D : PlaneMap) := (D 1 + I*D I)/2

public lemma split (D : PlaneMap) (z : ℂ) : D z = dz D*z + db D*conj z := by
  have v : z = z.re • (1:ℂ) + z.im • I := by simp [Complex.real_smul]
  have e : D z = z.re • D 1 + z.im • D I := by
    conv => lhs; rw [v]
    rw [map_add,map_smul,map_smul]
  rw [e,dz,db,Complex.real_smul,Complex.real_smul]
  apply Complex.ext <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

public lemma norm_bound (D : PlaneMap) : ‖D‖ ≤ ‖dz D‖+‖db D‖ := by
  refine D.opNorm_le_bound (by positivity) fun z ↦ ?_
  rw [split D z,add_mul]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])

public lemma determinant (D : PlaneMap) : D.det = ‖dz D‖^2 - ‖db D‖^2 := by
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply,Complex.basisOneI,dz,db,
    Complex.normSq_apply]
  ring
end Copies
end
end MandelbrotArea.Periods.Surgery
