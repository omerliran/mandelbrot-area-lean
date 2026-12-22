module

public import MandelbrotArea.SurgeryAtlasAnalytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Ray.Misc.Complex

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The joint derivative and its time response
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AtlasMotion
open Real (circleAverage)
open Perturbation Hybrid
open Susceptibility.Phase.Blocks.KernelModulus
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
/-- The spatial derivative of the chart motion. -/
@[expose] public def slopeAt (A : Atlas T) (e c : ℂ) := deriv (move A e) c

public lemma slope_eq (A : Atlas T) (p : ‖e‖ < 1) (m : c ∈ attracting) :
    slopeAt A e c = fderiv ℂ (uncurry (move A)) (e,c) (0,1) :=
  ((analytic A p m).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq c
    ((hasDerivAt_const c e).prodMk (hasDerivAt_id' c)) rfl).deriv

public theorem slope_analytic (A : Atlas T) :
    AnalyticOnNhd ℂ (uncurry (slopeAt A)) (ball 0 1 ×ˢ attracting) := by
  rintro ⟨e,c⟩ ⟨p,m⟩
  let q := ContinuousLinearMap.apply ℂ ℂ ((0:ℂ),(1:ℂ))
  have t := (q.analyticAt _).comp (analytic A (mem_ball_zero_iff.mp p) m).fderiv
  apply t.congr
  filter_upwards [(isOpen_ball.prod attracting_open).eventually_mem
    (show (e,c) ∈ ball (0:ℂ) 1 ×ˢ attracting from ⟨p,m⟩)] with z b
  exact (slope_eq A (mem_ball_zero_iff.mp b.1) b.2).symm

public lemma slope_time (A : Atlas T) (m : c ∈ attracting) :
    AnalyticOnNhd ℂ (fun e ↦ slopeAt A e c) (ball 0 1) := by
  intro e p
  exact (slope_analytic A (e,c) ⟨p,m⟩).comp_of_eq
    (show AnalyticAt ℂ (fun z ↦ (z,c)) e from analyticAt_id.prod analyticAt_const) rfl

public lemma slope_zero (A : Atlas T) (c : ℂ) : slopeAt A 0 c = 1 := by
  rw [slopeAt,start,deriv_id]

public theorem slope_deriv (A : Atlas T) (m : c ∈ attracting) :
    deriv (fun t ↦ slopeAt A t c) 0 = deriv (speed A) c := by
  have v : changeAt (uncurry (move A)) 0 =ᶠ[𝓝 c] speed A :=
    (attracting_open.eventually_mem m).mono fun _ b ↦ (speed_eq A b).symm
  exact (mixed (analytic A (by simp : ‖(0:ℂ)‖ < 1) m)).symm.trans v.deriv_eq
end AtlasMotion

end
end MandelbrotArea.Periods.Surgery
