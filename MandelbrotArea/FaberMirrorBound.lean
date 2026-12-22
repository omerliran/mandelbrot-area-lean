module

public import MandelbrotArea.FaberMirrorFrame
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
# Koebe control on the outer half of the parameter disk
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

public lemma Frame.reciprocal (h : Frame g) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧ InjOn F (ball 0 1) ∧
      F 0 = 0 ∧ deriv F 0 = 1 ∧ ∀ z ∈ punctured, F z = (g z)⁻¹ := by
  obtain ⟨f,H,j,k,e⟩ := h.numerator
  let F := fun w : ℂ ↦ w / f w
  have Z (w) (m : w ∈ ball (0:ℂ) 1) : F w = 0 ↔ w = 0 := by
    simp [F,div_eq_zero_iff,k _ m]
  have L (z) (m : z ∈ punctured) : F z = (g z)⁻¹ := by
    have u : z ≠ 0 := m.2
    have v : z*g z ≠ 0 := e z m ▸ k _ m.1
    have t := right_ne_zero_of_mul v
    unfold F
    rw [e z m]
    field_simp
  refine ⟨F,fun w m ↦ analyticAt_id.div (H _ m) (k _ m),?_,by simp [F],?_,L⟩
  · intro x u y v d
    by_cases l : x = 0
    · exact l.trans ((Z _ v).mp (d.symm.trans ((Z _ u).mpr l))).symm
    have t : y ≠ 0 := mt (fun p ↦ (Z _ u).mp (d.trans ((Z _ v).mpr p))) l
    apply h.inj ⟨u,l⟩ ⟨v,t⟩
    exact inv_injective ((L _ ⟨u,l⟩).symm.trans (d.trans (L _ ⟨v,t⟩)))
  · have v := (hasDerivAt_id' (0:ℂ)).div
      ((H 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt) (k _ (mem_ball_self one_pos))
    change deriv ((fun x : ℂ ↦ x) / f) 0 = 1
    simpa [j] using v.deriv

public lemma Frame.bound (h : Frame g) (a : z ∈ punctured) (q : 1/2 ≤ ‖z‖) :
    ‖g z‖ ≤ 8 := by
  obtain ⟨F,A,E,l,d,k⟩ := h.reciprocal
  have H := koebe_quarter' (A.mono (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)))
    (E.mono (ball_subset_ball (by norm_num)))
  rw [d,norm_one,l] at H
  by_contra! W
  have B : F z ∈ ball 0 (1/2*1/4) := by
    rw [mem_ball_zero_iff,k z a,norm_inv,← one_div,div_lt_iff₀ (by linarith only [W])]
    linarith only [W]
  obtain ⟨y,Y,Z⟩ := H B
  have J := E (ball_subset_ball (by norm_num) Y) a.1 Z
  exact q.not_gt (J ▸ mem_ball_zero_iff.mp Y)
end Mirror
end
end MandelbrotArea.Faber
