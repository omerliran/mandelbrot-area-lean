module

public import MandelbrotArea.SurgeryCircuitJetCoverage
public import MandelbrotArea.RadialSumLogVarianceTransform
public import MandelbrotArea.RadialSumQuadraticSecondDifference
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
# Removing a finite list of logarithmic derivatives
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
/-- Completion of the first n logarithmic derivative coefficients
by a polynomial primitive vanishing at zero. -/
@[expose] public def primitive (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  ∑ i ∈ Finset.range n, z^(i+1)*(logarithmic f i / (i+1:ℂ))

public lemma primitive_an (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (primitive f n) z :=
  Finset.analyticAt_fun_sum _ fun i _ ↦ (analyticAt_id.pow (i+1)).fun_mul analyticAt_const

public lemma base (f : ℂ → ℂ) (n : ℕ) : primitive f n 0 = 0 := by
  simp [primitive]

public lemma primitive_coeff (f : ℂ → ℂ) (p : i < n) :
    coeff (primitive f n) (i+1) = logarithmic f i / (i+1:ℂ) := by
  unfold primitive
  rw [RadialSum.LogMean.Gap.coeff_fin (Finset.range n) (fun j _ ↦
    (show AnalyticAt ℂ (fun z ↦ z^(j+1)*(logarithmic f j/(j+1:ℂ))) 0 from
      (analyticAt_id.pow (j+1)).fun_mul analyticAt_const))]
  simp only [monomial,Nat.succ.injEq,Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr p)]

public lemma primitive_diff (f : ℂ → ℂ) (p : i < n) :
    coeff (deriv (primitive f n)) i = logarithmic f i := by
  rw [Reversion.diff,primitive_coeff f p,mul_div_cancel₀]
  exact_mod_cast (Nat.succ_ne_zero i)
end JetCut

end
end MandelbrotArea.Periods.Surgery
