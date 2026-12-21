module

public import MandelbrotArea.FaberProfileIndividual
public import MandelbrotArea.RadialSumAccessAnalytic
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

/-!
# Removing the pole of the inverse dynamical coordinate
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

@[expose] public def height (c : ℂ) := (superF 2).p c
public lemma height_pos (c : ℂ) : 0 < height c := (superF 2).p_pos c
public lemma height_bound (c : ℂ) : height c ≤ 1 := (superF 2).p_le_one

@[expose] public def diff (c z : ℂ) := external c z - z⁻¹
@[expose] public def fill (c : ℂ) :=
  update (diff c) 0 (limUnder (𝓝[≠] 0) (diff c))
@[expose] public def numerator (c z : ℂ) := 1+z*fill c z

public lemma pole (c : ℂ) : AnalyticAt ℂ (fill c) 0 := by
  let r := min (height c) (rinv 4⁻¹ c/4)
  have a : 0 < r := lt_min (height_pos c) (div_pos (rinv_pos (by norm_num)) (by norm_num))
  have t := ball_mem_nhds (0:ℂ) a
  have h : DifferentiableOn ℂ (diff c) (ball (0:ℂ) r \ {0}) := by
    intro z y
    have v : z ≠ 0 := y.2
    have l : ‖z‖ < height c := (mem_ball_zero_iff.mp y.1).trans_le (min_le_left ..)
    exact ((external_analytic (norm_pos_iff.mpr v) l).differentiableAt.sub
      (differentiableAt_id.inv v)).differentiableWithinAt
  have b : BddAbove (norm ∘ diff c '' (ball (0:ℂ) r \ {0})) := by
    refine ⟨4,?_⟩
    rintro _ ⟨z,m,rfl⟩
    exact sray_le (d:=2) (c:=c) ((mem_ball_zero_iff.mp m.1).trans_le (min_le_right ..))
  exact (Complex.differentiableOn_update_limUnder_of_bddAbove t h b).analyticAt t

public lemma analytic (h : ‖z‖ < height c) : AnalyticAt ℂ (numerator c) z := by
  have e : AnalyticAt ℂ (fill c) z := by
    by_cases v : z=0
    · subst z;exact pole c
    have a : AnalyticAt ℂ (diff c) z :=
      (external_analytic (norm_pos_iff.mpr v) h).sub (analyticAt_id.inv v)
    exact a.congr ((eventually_ne_nhds v).mono fun _ l ↦ (update_of_ne l _ _).symm)
  exact analyticAt_const.add (analyticAt_id.mul e)

public lemma zero (c : ℂ) : numerator c 0 = 1 := by simp [numerator]

public lemma off (h : z ≠ 0) (c : ℂ) : numerator c z = z*external c z := by
  rw [numerator,fill,update_of_ne h,diff,mul_sub,mul_inv_cancel₀ h]
  ring
end Dynamical
end
end MandelbrotArea.Faber
