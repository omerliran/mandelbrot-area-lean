module

public import MandelbrotArea.SurgeryEnergyQuartic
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
# The real Jacobian series grouped by total degree
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AreaSeries
open Real (circleAverage)
open Perturbation (Atlas)
open AtlasMotion
open scoped ENNReal
open TimeEnergy
open Susceptibility.Phase.Blocks.KernelModulus
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
/-- Time Taylor coefficient evaluated on a displacement. -/
@[expose] public def step (A : Atlas T) (e : ℂ) (n : ℕ) (z : ℂ) :=
  row A n z * e^n

/-- The homogeneous part of total degree n in the real area density. -/
@[expose] public def part (A : Atlas T) (e : ℂ) (n : ℕ) (z : ℂ) :=
  (∑ i ∈ Finset.range (n+1), step A e i z * conj (step A e (n-i) z)).re

public lemma steps (A : Atlas T) (p : ‖e‖ < 1) (m : c ∈ attracting) :
    HasSum (fun n ↦ step A e n c) (slopeAt A e c) := by
  refine (Complex.hasSum_taylorSeries_on_ball (slope_time A m).differentiableOn
    (mem_ball_zero_iff.mpr p)).congr_fun fun j ↦ ?_
  simp only [step,row,coeff,sub_zero,smul_eq_mul]
  ring

public theorem jacobian_series (A : Atlas T) (p : ‖e‖ < 1) (m : c ∈ attracting) :
    HasSum (fun n ↦ part A e n c) (‖slopeAt A e c‖^2) := by
  have y := steps A p m
  have b : HasSum (fun n ↦ conj (step A e n c)) (conj (slopeAt A e c)) :=
    y.map (starRingEnd ℂ) Complex.continuous_conj
  have d := hasSum_sum_range_mul_of_summable_norm y.summable.norm b.summable.norm
  rw [y.tsum_eq,b.tsum_eq,Complex.mul_conj,Complex.normSq_eq_norm_sq] at d
  exact Complex.reCLM.hasSum d

public lemma part_zero (A : Atlas T) (e c : ℂ) : part A e 0 c = 1 := by
  simp [part,step,row_zero]

public lemma part_one (A : Atlas T) (e : ℂ) (m : c ∈ attracting) :
    part A e 1 c = 2*(e*deriv (speed A) c).re := by
  simp [part,step,Finset.sum_range_succ,row_zero,row_one A m,Complex.mul_re]
  ring
end AreaSeries

end
end MandelbrotArea.Periods.Surgery
