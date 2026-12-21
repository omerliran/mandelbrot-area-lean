module

public import MandelbrotArea.FaberDyadic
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
# Exact Gram matrix of the critical derivatives and its area entry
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
/-- The full mixed moment matrix of the critical parameter derivatives. -/
public theorem orbit_sum (l : k ≤ n) :
    HasSum (fun j : ℕ ↦ (π:ℂ)*j *
      (conj (a n (2^n+j))*a k (2^k+j)))
      ((π:ℂ)*((2^k:ℕ):ℂ)*0^(2^n-2^k:ℕ) - pairing MandelbrotArea.M (critical n) (critical k)) := by
  rw [mul_assoc]
  exact ((dyadic n).series (dyadic k) (Nat.pow_le_pow_right (by decide) l)).congr_fun
    fun j ↦ by simp only [entry,rest_coeff]

public theorem orbit_energy (n : ℕ) :
    HasSum (fun j : ℕ ↦ π * j * ‖a n (2^n+j)‖^2)
      (π*(2^n:ℕ) - ∫ c in MandelbrotArea.M, ‖deriv (critical n) c‖^2) := by
  have e := (dyadic n).identity (dyadic n) le_rfl
  rw [pair_self,pair_self,Nat.sub_self,pow_zero,mul_one,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_inj] at e
  have F := (dyadic n).dirichlet.real_sum
  rw [show π*((2^n:ℕ):ℝ) - (∫ c in MandelbrotArea.M, ‖deriv (critical n) c‖^2) =
    ∫ z in ball (0:ℂ) 1, density (rest n) z by
      rw [← e];exact add_sub_cancel_left _ _]
  exact F.congr_fun fun j ↦ by simp only [rest_coeff]

public theorem area_row :
    HasSum (fun j : ℕ ↦ π * j * ‖bcoeff 2 j‖^2) (π - volume.real MandelbrotArea.M) := by
  have h := orbit_energy 0
  simp only [pow_zero,Nat.cast_one,mul_one,critical,deriv_id,norm_one,one_pow,
    setIntegral_const,smul_eq_mul] at h
  refine h.congr_fun fun j ↦ ?_
  rw [Nat.add_comm,a_exterior]
end
end MandelbrotArea.Faber
