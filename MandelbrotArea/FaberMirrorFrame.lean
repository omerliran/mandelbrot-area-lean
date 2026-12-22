module

public import MandelbrotArea.FaberReverseExterior
public import MandelbrotArea.FaberDynamicalSet
public import MandelbrotArea.FaberHarmonicSaturation
public import MandelbrotArea.FaberParseval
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
# Exterior charts on a punctured disk and the Julia fibers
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

/-- An exterior parametrization written on the punctured disk. The origin
is omitted, and the pole has residue one. -/
public structure Frame (g : ℂ → ℂ) : Prop where
  inj : InjOn g punctured
  numerator : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 1) ∧ f 0 = 1 ∧
    (∀ z ∈ ball (0:ℂ) 1, f z ≠ 0) ∧ ∀ z ∈ punctured, f z = z*g z

@[expose] public def region (g : ℂ → ℂ) := (g '' punctured)ᶜ

public lemma Frame.analytic (h : Frame g) : AnalyticOnNhd ℂ g punctured := by
  obtain ⟨f,H,_,_,e⟩ := h.numerator
  intro z m
  have d : g =ᶠ[𝓝 z] (fun w ↦ f w / w) := by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds m] with w t
    rw [e w t,mul_div_cancel_left₀ _ (show w ≠ 0 from t.2)]
  exact ((H z m.1).div analyticAt_id (show z ≠ 0 from m.2)).congr d.symm

public lemma fiber (h : c ∈ M) : Frame (external c) ∧ region (external c) = Julia.body c := by
  have A : punctured ⊆ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < (superF 2).p c} := by
    rw [critical_height h]
    exact fun z m ↦ ⟨norm_pos_iff.mpr m.2,mem_ball_zero_iff.mp m.1⟩
  have E : region (external c) = Julia.body c := by
    ext w
    constructor
    · intro v
      by_contra t
      have u : ‖Julia.coord c w‖ < 1 := by
        rw [Julia.coord_norm]
        exact lt_of_le_of_ne (Julia.value_le _ _) (mt (Julia.body_iff h).mpr t)
      have p : 0 < ‖Julia.coord c w‖ := by rw [Julia.coord_norm]; exact Julia.value_pos _ _
      exact v ⟨_,⟨mem_ball_zero_iff.mpr u,norm_pos_iff.mp p⟩,Julia.invert h t⟩
    · rintro t ⟨z,m,rfl⟩
      have b := (Julia.body_iff h).mp t
      rw [external_value_of_ext (A m).1 (A m).2] at b
      exact (mem_ball_zero_iff.mp m.1).ne b
  refine ⟨⟨(external_injOn_of_ext c).mono A,Dynamical.numerator c,?_,
    Dynamical.zero c,?_,fun _ t ↦ Dynamical.off t.2 c⟩,E⟩
  · intro z m
    exact Dynamical.analytic (by rw [height,critical_height h]; exact mem_ball_zero_iff.mp m)
  · intro z m
    by_cases e : z = 0
    · rw [e,Dynamical.zero]; exact one_ne_zero
    rw [Dynamical.off e]
    exact mul_ne_zero e (fun l ↦ (show (0:ℂ) ∈ region (external c) by
      rw [E]; exact Julia.origin h) ⟨z,⟨m,e⟩,l⟩)
end Mirror
end
end MandelbrotArea.Faber
