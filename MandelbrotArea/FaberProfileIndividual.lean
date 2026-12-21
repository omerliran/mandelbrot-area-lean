module

public import MandelbrotArea.FaberProfileSigned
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
# Recovering any single moment and the Mandelbrot area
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

variable {K : ℕ} {ξ ζ : ℕ × ℕ} {U V : ℕ × ℕ → ℝ}

variable {N : ℕ → ℕ}

@[expose] public def extract (m n : ℕ) :=
  ∑ j ∈ range (side n), ((m:ℝ)+1-j)*cost n (m,j)

public lemma single_sample (h : m < side n) :
    sample (signedWeight (fun i ↦ if i=m then 1 else 0)) (side n) n = extract m n := by
  unfold sample box
  rw [Finset.sum_product,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr h)]
  · simp [signedWeight,extract]
  intro i _ l
  simp [signedWeight,l]

public theorem extract_limit (m : ℕ) :
    Tendsto (extract m) atTop (𝓝 (orbitCost m)) := by
  let Y (i : ℕ) := if i=m then (1:ℝ) else 0
  have u : ∀ i, |Y i| ≤ 1 := by intro i;unfold Y;split <;> simp
  have t := signed_limit u side_top (Eventually.of_forall side_bound)
  rw [tsum_eq_single m (fun i e ↦ by simp [Y,e]),show Y m = 1 by simp [Y],one_mul] at t
  exact t.congr' ((side_top.eventually (eventually_gt_atTop m)).mono fun _ e ↦ single_sample e)

public lemma first_field (c : ℂ) : field 0 c = 1/4 := by
  have s : polynomial (0+1) = fun x ↦ -((2:ℂ)⁻¹*x) := funext fun x ↦ level_one _ _ _
  rw [field,density,s,(((hasDerivAt_id' c).const_mul ((2:ℂ)⁻¹)).fun_neg).deriv]
  norm_num

public lemma first_mass :
    orbitCost 0 = volume.real MandelbrotArea.M/(4*π) := by
  rw [orbitCost,mass]
  have h : density (polynomial (0+1)) = fun _ ↦ 1/4 := funext first_field
  rw [h,setIntegral_const,smul_eq_mul]
  ring

public theorem area :
    Tendsto (fun n ↦ 4*π*extract 0 n) atTop (𝓝 (volume.real MandelbrotArea.M)) := by
  have t := (extract_limit 0).const_mul (4*π)
  rwa [first_mass,mul_div_cancel₀ _ (by positivity)] at t
end Profile
end
end MandelbrotArea.Faber
