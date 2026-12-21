module

public import MandelbrotArea.FaberShiftTail
public import MandelbrotArea.FaberShiftRadial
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
# A uniform circle average bound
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
namespace Shifts
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

public lemma finite_mean (p : 0 < R) (q : R < 1) (h : 0 < k) (F : Finset ℕ) :
    ‖∑ m ∈ F, circleAverage (tone k m) 0 R‖ ≤
      1 - ∑ m ∈ F, circleAverage (Dynamical.term m) 0 R := by
  have e (m : ℕ) : ContinuousOn (Dynamical.term m) (sphere (0:ℂ) R) :=
    continuousOn_const.mul (((expansion (m+1)).regular.continuousOn.mono
      (fun _ a ↦ (on_sphere p q a).1)).norm.pow 2)
  have a : ContinuousOn (fun z : ℂ ↦ conj (z^k)) (sphere 0 R) :=
    (continuousOn_id.fun_pow k).star
  have b (m : ℕ) : ContinuousOn (tone k m) (sphere (0:ℂ) R) :=
    a.mul (Complex.continuous_ofReal.comp_continuousOn (e m))
  have l : ContinuousOn (fun z ↦ conj (z^k) - ∑ m ∈ F, tone k m z)
      (sphere (0:ℂ) R) := a.sub (continuousOn_finsetSum _ fun m _ ↦ b m)
  have u : ContinuousOn (fun z ↦ 1 - ∑ m ∈ F, Dynamical.term m z)
      (sphere (0:ℂ) R) := continuousOn_const.sub (continuousOn_finsetSum _ fun m _ ↦ e m)
  have v := Real.norm_circleAverage_le_circleAverage_norm.trans
    (Real.circleAverage_mono (l.norm.circleIntegrable p.le) (u.circleIntegrable p.le)
      (by rw [abs_of_pos p];exact fun z g ↦ residual_le (on_sphere p q g) F k))
  have xi : ∀ m ∈ F, CircleIntegrable (tone k m) 0 R := fun m _ ↦ (b m).circleIntegrable p.le
  have yi : ∀ m ∈ F, CircleIntegrable (Dynamical.term m) 0 R :=
    fun m _ ↦ (e m).circleIntegrable p.le
  rwa [Real.circleAverage_fun_sub (a.circleIntegrable p.le) (CircleIntegrable.fun_sum F xi),
    Real.circleAverage_fun_sub (circleIntegrable_const ..) (CircleIntegrable.fun_sum F yi),
    Real.circleAverage_const,mode_zero h,Real.circleAverage_fun_sum xi,
    Real.circleAverage_fun_sum yi,zero_sub,norm_neg] at v
end Shifts
end
end MandelbrotArea.Faber
