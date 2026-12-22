module

public import MandelbrotArea.SurgeryAreaRealGradient
public import MandelbrotArea.SurgeryMean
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
# Extracting the first angular mode of an analytic function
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
public lemma average (a : AnalyticOnNhd ℂ f (ball 0 1)) (p : 0 ≤ R) (q : R < 1) :
    circleAverage f 0 R = f 0 := by
  apply DiffContOnCl.circleAverage
  apply DifferentiableOn.diffContOnCl
  rw [abs_of_nonneg p]
  exact a.differentiableOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball q))

public lemma mean_conj (p : 0 ≤ R) (q : R < 1) :
    circleAverage (conj : ℂ → ℂ) 0 R = 0 := by
  have y : AnalyticOnNhd ℂ (id : ℂ → ℂ) (ball 0 1) := fun _ _ ↦ analyticAt_id
  have j := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm
    ((y.continuousOn.mono (sphere_subset_ball q)).circleIntegrable p)
  rw [average y p q] at j
  exact j.trans (map_zero _)

public theorem first_fourier (a : AnalyticOnNhd ℂ f (ball 0 1)) (p : 0 ≤ R) (q : R < 1) :
    circleAverage (fun z ↦ f z * conj z) 0 R = R^2 • deriv f 0 := by
  have d : AnalyticOnNhd ℂ (dslope f 0) (ball 0 1) := fun _ m ↦ (a _ m).dslope
  have y : EqOn (fun z ↦ f z * conj z)
      (fun z ↦ f 0 • conj z + R^2 • dslope f 0 z) (sphere 0 |R|) := by
    intro z m
    have w := sub_smul_dslope f 0 z
    rw [sub_zero,smul_eq_mul] at w
    have e : z*conj z = ((R^2:ℝ):ℂ) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mem_sphere_zero_iff_norm.mp m,sq_abs]
    dsimp only
    rw [smul_eq_mul,Complex.real_smul,← e]
    linear_combination -conj z * w
  rw [Real.circleAverage_congr_sphere y,Real.circleAverage_fun_add
    (f₁:=fun z : ℂ ↦ f 0 • conj z) (f₂:=fun z ↦ R^2 • dslope f 0 z)
    ((Complex.continuous_conj.continuousOn.const_smul (f 0)).circleIntegrable p)
    (((d.continuousOn.mono (sphere_subset_ball q)).const_smul (R^2)).circleIntegrable p),
    Real.circleAverage_fun_smul,Real.circleAverage_fun_smul,mean_conj p q,average d p q,
    dslope_same,smul_zero,zero_add]
end AreaMoments

end
end MandelbrotArea.Periods.Surgery
