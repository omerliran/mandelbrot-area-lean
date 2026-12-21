module

public import MandelbrotArea.FaberDynamicalExterior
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

/-!
# Circle means of the dynamical polynomial coefficients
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
open Profile
namespace Dynamical

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

public lemma norm_disk (h : AnalyticOnNhd ℂ B (ball 0 1)) (p : 0 ≤ R) (q : R < 1) :
    HasSum (fun j ↦ ‖coeff B j‖^2*(R^2)^j)
      (circleAverage (fun z ↦ ‖B z‖^2) 0 R) := by
  let g := fun w : ℂ ↦ B ((R:ℂ)*w)
  have d : ContinuousOn g (sphere (0:ℂ) 1) := by
    apply h.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
    intro w e
    change (R:ℂ)*w ∈ ball (0:ℂ) 1
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg p,
      mem_sphere_zero_iff_norm.mp e,mul_one]
    exact q
  have a := Complex.reCLM.hasSum (cross (disk_series h p q) (disk_series h p q))
  rw [← Complex.reCLM.circleAverage_comp_comm
    (ContinuousOn.circleIntegrable (f:=fun z ↦ g z * conj (g z)) zero_le_one (d.mul d.star))] at a
  have l : circleAverage (fun w ↦ ‖g w‖^2) 0 1 =
      circleAverage (fun z ↦ ‖B z‖^2) 0 R := by
    simp only [g,Real.circleAverage_def,circleMap_zero,Complex.ofReal_one,one_mul]
  rw [← l]
  simp only [comp_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.reCLM_apply,Complex.ofReal_re] at a
  refine a.congr_fun fun j ↦ ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg p,mul_pow,pow_right_comm R j 2]

@[expose] public def damp (R : ℝ) (x : ℕ × ℕ) := weights x * (R^2)^x.2

public lemma term_mean (p : 0 ≤ R) (q : R < 1) (m : ℕ) :
    HasSum (fun j ↦ damp R (m,j)) (circleAverage (term m) 0 R) := by
  have e : term m = fun z ↦ (2*(m:ℝ)+1) • ‖Profile.regular (m+1) z‖^2 := rfl
  rw [e,Real.circleAverage_fun_smul,smul_eq_mul]
  refine ((norm_disk (expansion (m+1)).regular p q).mul_left _).congr_fun fun j ↦ ?_
  rw [taylor_value]
  exact mul_assoc ..
end Dynamical
end
end MandelbrotArea.Faber
