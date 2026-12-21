module

public import MandelbrotArea.FaberCut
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The complementary mass is the signed Dirichlet pairing on the Mandelbrot set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

/-- Dirichlet pairing with area measure (no normalization by π). -/
@[expose] public def pairing (S : Set ℂ) (P Q : ℂ → ℂ) :=
  ∫ z in S, conj (deriv P z)*deriv Q z

public lemma on_set (e : z ∈ MandelbrotArea.M) :
    cut P Q =ᶠ[𝓝 z] form P Q := by
  apply cut_local
  have k : ‖z‖ ≤ 2 := by
    rw [M_eq_multibrot] at e
    exact le_of_not_gt fun h ↦ not_multibrot_of_two_lt (n:=0) h e
  linarith only [k]

public lemma ext_mass (a : ∀ z, AnalyticAt ℂ P z) (b : ∀ z, AnalyticAt ℂ Q z) :
    (∫ z in MandelbrotArea.Mᶜ, bar (cut P Q) z) = -(2 * pairing MandelbrotArea.M P Q) := by
  have E := integral_add_compl Periods.M_measurable (cut_finite a b)
  have h (z) (y : z ∈ MandelbrotArea.M) :
      bar (cut P Q) z = 2 * (conj (deriv P z)*deriv Q z) := by
    rw [← form_bar (a z) (b z)]
    simp only [bar,(on_set (P:=P) (Q:=Q) y).fderiv_eq]
  rw [zero (fun z ↦ cut_cont (a z) (b z)) (by norm_num : (0:ℝ)<10)
      (fun _ ↦ cut_large),setIntegral_congr_fun Periods.M_measurable h,
      integral_const_mul] at E
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
end
end MandelbrotArea.Faber
