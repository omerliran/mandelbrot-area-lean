module

public import MandelbrotArea.SurgeryMomentsAngle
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

import Ray.Misc.Complex

import Mathlib.Analysis.Calculus.Deriv.Prod

import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A two-term formula for the weighted circle average
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AreaMoments
open Real (circleAverage)
open Perturbation (Atlas)
open AtlasMotion
open scoped ENNReal
open TimeEnergy AreaSeries AreaReal
open Complex (I)
open MandelbrotArea.Interior
open Susceptibility.Phase.Blocks
open scoped ComplexConjugate
open Susceptibility.Phase.Blocks.KernelModulus
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
/-- Pair an analytic function with the conjugate of a linear polynomial. -/
@[expose] public def pairing (f : ℂ → ℂ) (z : ℂ) := f z - f z * conj z

public lemma pairing_cont (a : AnalyticOnNhd ℂ f (ball 0 1)) :
    ContinuousOn (pairing f) (ball 0 1) :=
  a.continuousOn.sub (a.continuousOn.mul Complex.continuous_conj.continuousOn)

public lemma pairing_mean (a : AnalyticOnNhd ℂ f (ball 0 1)) (p : 0 ≤ R) (q : R < 1) :
    circleAverage (pairing f) 0 R = f 0 - R^2 • deriv f 0 := by
  have d := a.continuousOn.mono (sphere_subset_ball q)
  unfold pairing
  rw [Real.circleAverage_fun_sub (f₂:=fun z ↦ f z * conj z) (d.circleIntegrable p)
    ((d.mul Complex.continuous_conj.continuousOn).circleIntegrable p),
    average a p q,first_fourier a p q]

public lemma inner_eq (a : AnalyticOnNhd ℂ f (ball 0 1)) (p : 0 < R) (q : R < 1) :
    R • (∫ t in Ioo (-π) π, pairing f (circleMap 0 R t)) =
      R • ((2*π) • f 0) - R^3 • ((2*π) • deriv f 0) := by
  rw [Pushforward.circle_constant (pairing_mean a p.le q),smul_sub,smul_sub]
  simp only [smul_smul]
  congr 2
  ring
end AreaMoments

end
end MandelbrotArea.Periods.Surgery
