module

public import MandelbrotArea.SurgeryJetCutRemove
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
# Removing lower-order variation without changing any zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace JetCut
open Real (circleAverage)
open CircuitJet
open RadialSum.LogMean.Variance (monomial)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- Exponential normalization leaves every zero unchanged. -/
@[expose] public def corrected (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  f z * Complex.exp (-primitive f n z)

public lemma corrected_an (a : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (corrected f n) z :=
  a.mul (primitive_an f n z).neg.cexp

public lemma corrected_zero (f : ℂ → ℂ) (n : ℕ) : corrected f n 0 = f 0 := by
  simp [corrected,base]

public lemma slope_id (a : AnalyticAt ℂ f 0) (v : f 0 ≠ 0) (n : ℕ) :
    deriv (corrected f n) =ᶠ[𝓝 0] fun z ↦
      (deriv f z / f z - deriv (primitive f n) z) * corrected f n z := by
  filter_upwards [a.eventually_analyticAt,a.continuousAt.eventually_ne v] with z m p
  have b := (primitive_an f n z).differentiableAt.hasDerivAt
  have y := m.differentiableAt.hasDerivAt.fun_mul b.neg.cexp
  unfold corrected
  refine y.deriv.trans ?_
  simp only [Pi.neg_apply]
  field_simp
  ring
end JetCut

end
end MandelbrotArea.Periods.Surgery
