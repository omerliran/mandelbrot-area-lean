module

public import MandelbrotArea.TraceWideUniform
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Measurable weights on individual inverse sheets
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Fiber
open Loose Wide
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {P : ℕ → Set ℂ} {X Y : ℂ → ℝ≥0∞} {B : ℝ≥0∞}

/-- A multiplicity budget for a weighted restriction, expressed
on finite subsets so that no global ordering of roots is needed. -/
@[expose] public def Bound (f : ℂ → ℂ) (S : Set ℂ) (X : ℂ → ℝ≥0∞) (B : ℝ≥0∞) :=
  ∀ w : ℂ, ∀ I : Finset ℂ, (∀ z ∈ I, z ∈ S ∧ f z = w) → ∑ z ∈ I, X z ≤ B

@[expose] public def push (f : ℂ → ℂ) (S : Set ℂ) (X : ℂ → ℝ≥0∞) :=
  (f '' S).indicator (X ∘ invFunOn f S)

public lemma push_eq (a : InjOn f S) (v : z ∈ S) :
    push f S X (f z) = X z := by
  rw [push,indicator_of_mem (mem_image_of_mem _ v),comp_apply,a.leftInvOn_invFunOn v]

public lemma push_out (X : ℂ → ℝ≥0∞) (v : w ∉ f '' S) : push f S X w = 0 :=
  indicator_of_notMem v _

public lemma push_measurable (a : ∀ z, AnalyticAt ℂ f z) (b : MeasurableSet S)
    (v : InjOn f S) (d : Measurable X) : Measurable (push f S X) := by
  intro V h
  have e : push f S X ⁻¹' V = f '' (S ∩ X ⁻¹' V) ∪
      ((f '' S)ᶜ ∩ {w : ℂ | (0:ℝ≥0∞) ∈ V}) := by
    ext w
    by_cases m : w ∈ f '' S
    · obtain ⟨x,y,rfl⟩ := m
      rw [mem_preimage,push_eq v y,mem_union]
      constructor
      · exact fun t ↦ Or.inl ⟨x,⟨y,t⟩,rfl⟩
      rintro (⟨z,⟨k,t⟩,q⟩|⟨n,_⟩)
      · exact (v k y q) ▸ (show X z ∈ V from t)
      exact (n (mem_image_of_mem _ y)).elim
    rw [mem_preimage,push_out X m,mem_union]
    refine ⟨fun t ↦ Or.inr ⟨m,t⟩,?_⟩
    rintro (⟨z,⟨k,_⟩,q⟩|⟨_,t⟩)
    · exact (m ⟨z,k,q⟩).elim
    exact t
  rw [e]
  exact (sheet_image a (b.inter (d h)) (v.mono inter_subset_left)).union
    ((sheet_image a b v).compl.inter (isOpen_const.measurableSet))

public lemma push_integral (a : ∀ z, AnalyticAt ℂ f z) (b : MeasurableSet S)
    (v : InjOn f S) (X Y : ℂ → ℝ≥0∞) :
    (∫⁻ z in S, jac (deriv f z) * (X z * Y (f z))) =
      ∫⁻ w, push f S X w * Y w := by
  have U : (fun w ↦ push f S X w * Y w) =
      (f '' S).indicator (fun w ↦ push f S X w * Y w) := by
    ext w
    by_cases h : w ∈ f '' S
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h,push_out X h,zero_mul]
  rw [U,lintegral_indicator (sheet_image a b v),← sheet_integral a b v]
  exact setLIntegral_congr_fun b fun z h ↦ by rw [push_eq v h]
end Fiber
end Tube

end
end MandelbrotArea.Periods.Backward
