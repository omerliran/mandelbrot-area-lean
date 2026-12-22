module

public import MandelbrotArea.FaberMirrorBound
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

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The omitted compact region and behavior at infinity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Mirror
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

public lemma Frame.large (h : Frame g) : ∀ᶠ z in 𝓝[≠] (0:ℂ), 10 ≤ ‖g z‖ := by
  obtain ⟨f,A,v,_,e⟩ := h.numerator
  have d := (A 0 (mem_ball_self one_pos)).continuousAt.norm.eventually
    (lt_mem_nhds (show 1/2 < ‖f 0‖ by rw [v,norm_one]; norm_num))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds d,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/20)),
    self_mem_nhdsWithin] with z b t m
  change 1/2 < ‖f z‖ at b
  rw [e z ⟨ball_subset_ball (by norm_num) t,m⟩,norm_mul] at b
  exact le_of_mul_le_mul_left (by linarith only [b,mem_ball_zero_iff.mp t])
    (norm_pos_iff.mpr (show z ≠ 0 from m))

public lemma Frame.contained (h : Frame g) (v : z ∈ region g) : ‖z‖ ≤ 4 := by
  obtain ⟨F,A,E,l,d,k⟩ := h.reciprocal
  have H := koebe_quarter A E
  rw [d,norm_one,l] at H
  by_contra! W
  have p : 0 < ‖z‖ := by linarith
  obtain ⟨w,t,e⟩ := H (mem_ball_zero_iff.mpr (show ‖z⁻¹‖ < 1/4 by
    rw [norm_inv,← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) W))
  have u : w ≠ 0 := by
    intro b
    rw [b,l] at e
    exact inv_ne_zero (norm_pos_iff.mp p) e.symm
  rw [k w ⟨t,u⟩] at e
  exact v ⟨w,⟨t,u⟩,inv_injective e⟩

public lemma Frame.measurable (h : Frame g) : MeasurableSet (region g) :=
  (punctured_measurable.image_of_continuousOn_injOn h.analytic.continuousOn h.inj).compl
end Mirror
end
end MandelbrotArea.Faber
