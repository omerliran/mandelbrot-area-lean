module

public import MandelbrotArea.FaberDynamicalLaw
public import MandelbrotArea.FaberDynamicalSub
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
# The even coefficients solve the same triangular recurrence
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

@[expose] public def stretch (b : ℕ → ℂ) (j : ℕ) :=
  if 2 ∣ j then b (j/2) else 0

public lemma stretch_square (b : ℕ → ℂ) (j : ℕ) :
    Layers.conv (stretch b) j = stretch (Layers.conv b) j := by
  by_cases p : 2 ∣ j
  · obtain ⟨k,rfl⟩ := p
    rw [stretch.eq_def (Layers.conv b),ite_eq_left (by omega),show 2*k/2=k by omega,
      Layers.conv,Layers.conv,Finset.sum_range_succ,Finset.sum_range_succ]
    congr 1
    · rw [← evens (fun i ↦ b i * b (k-i)) k]
      apply Finset.sum_congr rfl
      intro i e
      have t := Finset.mem_range.mp e
      by_cases h : 2 ∣ i
      · rw [stretch,stretch,ite_eq_left h,ite_eq_left h,ite_eq_left (by omega),
          show (2*k-i)/2 = k-i/2 by omega]
      rw [stretch,ite_eq_right h,ite_eq_right h,zero_mul]
    rw [Nat.sub_self,Nat.sub_self,stretch,stretch,ite_eq_left (by omega),
      show 2*k/2=k by omega,ite_eq_left (by omega),Nat.zero_div]
  rw [stretch.eq_def (Layers.conv b),ite_eq_right p,Layers.conv]
  apply Finset.sum_eq_zero
  intro i h
  have e := Finset.mem_range.mp h
  by_cases y : 2 ∣ i
  · rw [stretch.eq_def b (j-i),ite_eq_right (by omega),mul_zero]
  rw [stretch,ite_eq_right y,zero_mul]

@[expose] public def model (c : ℂ) (i : ℕ) := polynomial i c

public lemma model_eq (c : ℂ) (j : ℕ) :
    Layers.conv (model c) j + (if j=1 then c else 0) = stretch (model c) j := by
  have w := Layers.square (2:ℂ)⁻¹ c 1 (by norm_num) j
  simp only [one_pow,one_mul] at w
  exact w

public lemma stretched_eq (c : ℂ) (j : ℕ) :
    Layers.conv (stretch (model c)) j + (if j=2 then c else 0) =
      stretch (stretch (model c)) j := by
  rw [stretch_square,stretch.eq_def (Layers.conv _),stretch.eq_def (stretch _)]
  by_cases q : 2 ∣ j
  · rw [ite_eq_left q,ite_eq_left q,← model_eq]
    simp only [show j/2=1 ↔ j=2 by omega]
  rw [ite_eq_right q,ite_eq_right q,ite_eq_right (by omega),add_zero]
end Dynamical
end
end MandelbrotArea.Faber
