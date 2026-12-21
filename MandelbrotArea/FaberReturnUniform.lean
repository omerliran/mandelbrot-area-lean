module

public import MandelbrotArea.FaberReturnSmall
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
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# A uniform square root bound for visits near the critical point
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
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Return
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Access
open Periods.Renorm.Julia (value_iter)
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

open Periods (attracting attracting_open all_subset)
variable {G H : ℂ → ℝ}

@[expose] public def ν := volume.restrict angles

public instance angular_finite : IsFiniteMeasure ν := by
  constructor
  rw [ν,Measure.restrict_apply_univ,angles,Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

public lemma bracket (p : 0 < r) (q : r ≤ 1/2) :
    ∃ k, r^2 ≤ target (k+1) ∧ loss k ≤ 8*r := by
  have b : 1 ≤ (2*r)⁻¹ := (one_le_inv₀ (by positivity)).mpr (by linarith)
  obtain ⟨k,l,u⟩ := exists_nat_pow_near b (by norm_num : (1:ℝ) < 2)
  rw [← one_div,le_div_iff₀ (by positivity)] at l
  rw [← one_div,div_lt_iff₀ (by positivity),pow_succ] at u
  refine ⟨k,?_,?_⟩
  · have e : target (k+1) = (1/(2^k*2))^2 := by
      rw [target,div_pow,one_pow,div_pow,one_pow,← pow_succ,
        pow_right_comm,show (2:ℝ)^2 = 4 by norm_num]
    rw [e]
    exact pow_le_pow_left₀ p.le ((le_div_iff₀ (by positivity)).mpr (by linarith only [l])) _
  rw [loss,div_le_iff₀ (by positivity)]
  linarith only [u]

public lemma log_four : 1 ≤ log 4 := by
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

public lemma angle_volume : ν.real univ = 2*π := by
  rw [ν,measureReal_def,Measure.restrict_apply_univ,← measureReal_def,
    angles,Real.volume_real_Ioo,max_eq_left (by linarith [Real.pi_pos])]
  ring

public theorem near_return (n : ℕ) (p : 0 < r) :
    ν.real (short n (r^2)) ≤ 16*π*r := by
  by_cases q : r ≤ 1/2
  · obtain ⟨k,e,t⟩ := bracket p q
    have b : short n (r^2) ⊆ short n (target (k+1)) :=
      fun _ m ↦ le_trans m e
    calc
      _ ≤ ν.real (short n (target (k+1))) := measureReal_mono b
      _ ≤ log 4 * ν.real (short n (target (k+1))) :=
        le_mul_of_one_le_left measureReal_nonneg log_four
      _ ≤ 2*π*loss k := close_measure n k
      _ ≤ 2*π*(8*r) := mul_le_mul_of_nonneg_left t (by positivity)
      _ = _ := by ring
  refine (measureReal_mono (subset_univ _)).trans ?_
  rw [angle_volume]
  nlinarith [Real.pi_pos]
end Return
end
end MandelbrotArea.Faber
