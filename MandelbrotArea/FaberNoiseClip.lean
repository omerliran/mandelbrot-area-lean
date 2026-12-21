module

public import MandelbrotArea.FaberNoisePair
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

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson

/-!
# A bounded Lipschitz truncation of each radial log modulus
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
namespace Noise
open Return
open InnerProductSpace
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

@[expose] public def span (k : ℕ) := 4*((k:ℝ)+1)
@[expose] public def cap (k : ℕ) (x : ℝ) := max (Return.target k) (min 2 x)
@[expose] public def cutLog (k : ℕ) (x : ℝ) := log (cap k x)
@[expose] public def shortLog (k n : ℕ) (z : ℂ) := cutLog k ‖wave n z‖
@[expose] public def error (k n : ℕ) (z : ℂ) := |shortLog k n z - phase n z|

public lemma span_pos (k : ℕ) : 0 < span k := by unfold span;positivity

public lemma cap_pos (k : ℕ) (x : ℝ) : 0 < cap k x :=
  (positive k).trans_le (le_max_left _ _)

public lemma cut_cont (k : ℕ) : Continuous (cutLog k) :=
  (continuous_const.max (continuous_const.min continuous_id)).log
    (fun x ↦ (cap_pos k x).ne')

public lemma cap_lip (k : ℕ) (x y : ℝ) : |cap k x-cap k y| ≤ |x-y| := by
  unfold cap
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max ..).trans (max_le (by simp) le_rfl)

public lemma log_upper {x y : ℝ} (p : 0 < x) (q : Return.target k ≤ y) :
    log x-log y ≤ |x-y|/Return.target k := by
  have u := (positive _).trans_le q
  rw [← Real.log_div p.ne' u.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos p u)).trans ?_
  rw [div_sub_one u.ne']
  exact (div_le_div_of_nonneg_right (le_abs_self _) u.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (positive _) q)

public lemma short_lip (k n : ℕ) (z w : ℂ) :
    |shortLog k n z - shortLog k n w| ≤ ‖wave n z-wave n w‖/Return.target k := by
  let x := ‖wave n z‖
  let y := ‖wave n w‖
  have a (x y) : cutLog k x - cutLog k y ≤ |x-y|/Return.target k :=
    (log_upper (cap_pos k x) (le_max_left _ _ : Return.target k ≤ cap k y)).trans
      (div_le_div_of_nonneg_right (cap_lip ..) (positive _).le)
  have v := a y x
  rw [abs_sub_comm] at v
  refine le_trans (b:=|x-y|/Return.target k) ?_
    (div_le_div_of_nonneg_right (abs_norm_sub_norm_le ..) (positive _).le)
  exact abs_sub_le_iff.mpr ⟨a x y,v⟩

public lemma cut_bound (k : ℕ) (x : ℝ) : |cutLog k x| ≤ span k := by
  have a := Real.log_le_log (positive k) (le_max_left _ (min 2 x))
  rw [show log (Return.target k) = (k:ℝ)* -log 4 by
    rw [Return.target,Real.log_pow,one_div,Real.log_inv]] at a
  have b : log 4 ≤ 4 := Real.log_le_self (by norm_num)
  have h : cap k x ≤ 2 := max_le ((small k).trans (by norm_num)) (min_le_left ..)
  rw [cutLog,abs_le,span]
  constructor
  · change (k:ℝ)* -log 4 ≤ log (cap k x) at a
    nlinarith
  · linarith [Real.log_le_self (cap_pos k x).le]

public lemma short_bound (k n : ℕ) (z : ℂ) : |shortLog k n z| ≤ span k :=
  cut_bound ..
end Noise
end
end MandelbrotArea.Faber
