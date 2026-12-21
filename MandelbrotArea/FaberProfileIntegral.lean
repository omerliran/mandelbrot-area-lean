module

public import MandelbrotArea.FaberProfilePolynomial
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
# Summing the derivative integrals over every dynamical polynomial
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

@[expose] public def expense (m j : ℕ) := (j:ℝ)*‖value m j‖^2
@[expose] public def normCost (m : ℕ) := ∑' j, expense m j
@[expose] public def orbitCost (m : ℕ) := mass (polynomial (m+1))

public lemma orbit_nonneg (m : ℕ) : 0 ≤ orbitCost m :=
  div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) Real.pi_pos.le

public lemma expense_nonneg (m j : ℕ) : 0 ≤ expense m j := by unfold expense;positivity

public theorem cost_sum (m : ℕ) :
    HasSum (expense m) (((m:ℝ)+1)*size m-orbitCost m) := by
  have h := ((expansion (m+1)).identity).add
    ((size_sum m).hasSum.mul_left ((m:ℝ)+1))
  rw [add_comm (-mass _),← sub_eq_add_neg] at h
  refine h.congr_fun ?_
  intro j
  rw [work,taylor_value,expense,Nat.cast_succ]
  ring

public lemma norm_nonneg (m : ℕ) : 0 ≤ normCost m :=
  tsum_nonneg (expense_nonneg m)

public theorem account (m : ℕ) :
    normCost m + orbitCost m = ((m:ℝ)+1)*size m := by
  rw [normCost,(cost_sum m).tsum_eq,sub_add_cancel]

public lemma group_sum :
    HasSum (fun m ↦ normCost m + orbitCost m) ((total+volumeSum)/2) := by
  have h := summable_weights.prod.hasSum
  rw [← summable_weights.tsum_prod] at h
  refine ((h.add size_summable.hasSum).div_const 2).congr_fun ?_
  intro i
  simp only [weights,Layers.moment,tsum_mul_left,account,size]
  ring
end Profile
end
end MandelbrotArea.Faber
