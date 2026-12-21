module

public import MandelbrotArea.FaberProfileScale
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
# A signed Taylor formula for the dilated boundary integral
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

public lemma coefficient_product (a : AnalyticAt ℂ B 0) (d j : ℕ) (R : ℝ) :
    coeff (velocity B d) j*(R:ℂ)^j*conj (coeff B j*(R:ℂ)^j) =
      ((work B d j*(R^2)^j : ℝ):ℂ) := by
  rw [velocity_coeff a,map_mul,map_pow,Complex.conj_ofReal,work]
  push_cast
  rw [← Complex.ofReal_pow ‖coeff B j‖ 2,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,pow_right_comm]
  ring

public lemma fourier (h : AnalyticOnNhd ℂ B (ball 0 1)) (p : 0 ≤ R)
    (q : R < 1) (d : ℕ) :
    HasSum (fun j ↦ ((work B d j*(R^2)^j:ℝ):ℂ))
      (circleAverage (fun z ↦ velocity B d z*conj (B z)) 0 R) := by
  have u : AnalyticOnNhd ℂ (velocity B d) (ball 0 1) :=
    fun z l ↦ velocity_analytic (h z l) d
  rw [← dilate]
  exact (cross (disk_series u p q) (disk_series h p q)).congr_fun
    (fun j ↦ (coefficient_product (h _ (mem_ball_self one_pos)) d j R).symm)

@[expose] public def signal (P : ℂ → ℂ) (d : ℕ) (r : ℝ) :=
  ((r:ℂ)^2)^d * (∫ z in ball (0:ℂ) r, bar (chart P P) z)/(2*(π:ℂ))

public lemma Expansion.radial (h : Expansion P B d) (p : 1/2 ≤ R) (q : R < 1) :
    HasSum (fun j ↦ work B d j*(R^2)^j) (signal P d R).re := by
  have t : 0 ≤ R := by linarith only [p]
  have E : circleAverage (fun z ↦ velocity B d z*conj (B z)) 0 R =
      circleAverage (fun z ↦ ((R:ℂ)^2)^d • (z*chart P P z)) 0 R := by
    apply Real.circleAverage_congr_sphere
    rw [abs_of_nonneg t]
    exact fun z e ↦ h.rim p q e
  have l := fourier h.regular t q d
  have v : circleAverage (fun z ↦ velocity B d z*conj (B z)) 0 R = signal P d R := by
    rw [E,Real.circleAverage_fun_smul,smul_eq_mul,signal,
      circle t (fun z m ↦ chart_cont h.entire h.entire (closedBall_subset_ball q m)),
      Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have w := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp
  rw [v] at l
  simpa only [Complex.reCLM_apply,Complex.ofReal_re] using Complex.reCLM.hasSum l
end Profile
end
end MandelbrotArea.Faber
