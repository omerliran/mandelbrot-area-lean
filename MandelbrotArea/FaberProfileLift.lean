module

public import MandelbrotArea.FaberProfileHom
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

public import Ray.Multibrot.Tail
/-!
# Specializing the layer recursion analytically and formally
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

open Periods.Susceptibility (atOrigin origin_one origin_mul origin_scale)

public lemma eval_level (H J K : ℂ → ℂ) (d : ℕ) :
    level H J K d = fun z ↦ level (H z) (J z) (K z) d := by
  funext z
  exact level_map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z) H J K d

public lemma level_lift (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ g z)
    (c : AnalyticAt ℂ h z) (d : ℕ) :
    (level (⟨f,a⟩ : analyticRing z) ⟨g,b⟩ ⟨h,c⟩ d).val =
      fun w ↦ level (f w) (g w) (h w) d :=
  (level_map (analyticRing z).subtype ⟨f,a⟩ ⟨g,b⟩ ⟨h,c⟩ d).trans (eval_level f g h d)

public lemma level_analytic (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ g z)
    (c : AnalyticAt ℂ h z) (d : ℕ) :
    AnalyticAt ℂ (fun w ↦ level (f w) (g w) (h w) d) z := by
  rw [← level_lift a b c d]
  exact (level (⟨f,a⟩ : analyticRing z) ⟨g,b⟩ ⟨h,c⟩ d).property

public lemma level_taylor (a : AnalyticAt ℂ f 0) (b : AnalyticAt ℂ g 0)
    (c : AnalyticAt ℂ h 0) (d : ℕ) :
    atOrigin (fun w ↦ level (f w) (g w) (h w) d) =
      level (atOrigin f) (atOrigin g) (atOrigin h) d := by
  rw [← level_lift a b c d]
  exact level_map taylor ⟨f,a⟩ ⟨g,b⟩ ⟨h,c⟩ d
end Profile
end
end MandelbrotArea.Faber
