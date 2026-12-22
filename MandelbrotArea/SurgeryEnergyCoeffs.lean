module

public import MandelbrotArea.SurgeryEnergyMass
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

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic time coefficients on the attracting set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace TimeEnergy
open Real (circleAverage)
open Perturbation Hybrid
open AtlasMotion
open scoped ENNReal
open MandelbrotArea.Faber
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
@[expose] public def row (A : Atlas T) (n : ℕ) (c : ℂ) :=
  coeff (fun t ↦ slopeAt A t c) n

public lemma joint_iterated (A : Atlas T) (n : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ iteratedDeriv n
      (fun t ↦ slopeAt A t p.2) p.1) (ball 0 1 ×ˢ attracting) := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact slope_analytic A
  | succ n ih =>
    let F := fun p : ℂ × ℂ ↦ iteratedDeriv n (fun t ↦ slopeAt A t p.2) p.1
    intro z h
    let q := ContinuousLinearMap.apply ℂ ℂ ((1:ℂ),(0:ℂ))
    apply ((q.analyticAt _).comp (ih z h).fderiv).congr
    filter_upwards [(isOpen_ball.prod attracting_open).eventually_mem h] with w b
    have d := (ih w b).differentiableAt.hasFDerivAt
    have u : HasDerivAt (fun t ↦ F (t,w.2)) (fderiv ℂ F w (1,0)) w.1 :=
      d.comp_hasDerivAt_of_eq _ ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2)) rfl
    rw [iteratedDeriv_succ]
    exact u.deriv.symm

public lemma row_analytic (A : Atlas T) (n : ℕ) :
    AnalyticOnNhd ℂ (row A n) attracting := by
  intro c m
  exact ((joint_iterated A n (0,c) ⟨mem_ball_self one_pos,m⟩).comp_of_eq
    (show AnalyticAt ℂ (fun z ↦ ((0:ℂ),z)) c from analyticAt_const.prod analyticAt_id) rfl).div_const

public lemma row_zero (A : Atlas T) (c : ℂ) : row A 0 c = 1 := by
  simp [row,coeff,slope_zero]

public lemma row_one (A : Atlas T) (m : c ∈ attracting) :
    row A 1 c = deriv (speed A) c := by
  simp [row,coeff,slope_deriv A m]
end TimeEnergy

end
end MandelbrotArea.Periods.Surgery
