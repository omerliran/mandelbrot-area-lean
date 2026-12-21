module

public import MandelbrotArea.TraceFiberImage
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
# Change of variables with arbitrary inverse weights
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

public theorem bound_push (v : Bound f S X B) (u : Sheets f S P)
    (w : ℂ) (F : Finset ℕ) :
    ∑ i ∈ F, push f (P i) X w ≤ B := by
  let J := F.filter fun i ↦ w ∈ f '' P i
  have e : ∑ i ∈ J, push f (P i) X w = ∑ i ∈ F, push f (P i) X w := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i b h
    exact push_out X fun a ↦ h (Finset.mem_filter.mpr ⟨b,a⟩)
  have h : ∀ i ∈ J, w ∈ f '' P i := fun i k ↦ (Finset.mem_filter.mp k).2
  choose! z a b using h
  have r : InjOn z J := by
    intro i p j q k
    by_contra y
    exact disjoint_left.mp (u.apart y) (a _ p) (k.symm ▸ a _ q)
  have d : ∑ x ∈ J.image z, X x ≤ B := by
    apply v w
    intro x m
    obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp m
    exact ⟨u.sub _ (a _ l),b _ l⟩
  rw [Finset.sum_image r] at d
  rw [← e]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) d
  intro i l
  exact (congrArg (push f (P i) X) (b i l)).symm.trans (push_eq (u.inj i) (a i l))

public theorem weighted_sum (a : ∀ z, AnalyticAt ℂ f z) (b : MeasurableSet S)
    (h : Sheets f S P) (X Y : ℂ → ℝ≥0∞) :
    (∫⁻ z in S, jac (deriv f z) * (X z * Y (f z))) =
      ∑' i, ∫⁻ w, push f (P i) X w * Y w := by
  let g := fun z ↦ jac (deriv f z) * (X z * Y (f z))
  have E : S.indicator g = (⋃ i, P i).indicator g := by
    ext z
    by_cases m : z ∈ ⋃ i, P i
    · have v : z ∈ S := (iUnion_subset h.sub) m
      rw [indicator_of_mem m,indicator_of_mem v]
    rw [indicator_of_notMem m]
    by_cases v : z ∈ S
    · have e : deriv f z = 0 := by_contra fun e ↦ m (h.cover z v e)
      simp [indicator_of_mem v,g,jac,e]
    exact indicator_of_notMem v _
  change (∫⁻ z in S, g z) = _
  rw [← lintegral_indicator b,E,lintegral_indicator (MeasurableSet.iUnion h.measurable),
    lintegral_iUnion h.measurable h.apart]
  exact tsum_congr fun i ↦ push_integral a (h.measurable i) (h.inj i) X Y

public theorem weighted (a : ∀ z, AnalyticAt ℂ f z) (b : MeasurableSet S)
    (x : Measurable X) (y : Measurable Y) (v : Bound f S X B) :
    (∫⁻ z in S, jac (deriv f z) * (X z * Y (f z))) ≤ B * ∫⁻ w, Y w := by
  obtain ⟨P,h⟩ := sheets a b
  rw [weighted_sum a b h,ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  rw [← lintegral_finsetSum (Finset.range n) (f:=fun i w ↦ push f (P i) X w * Y w)
    (fun i _ ↦ (push_measurable a (h.measurable i) (h.inj i) x).mul y),
    ← lintegral_const_mul B y]
  apply lintegral_mono
  intro w
  change ∑ i ∈ Finset.range n, push f (P i) X w * Y w ≤ B * Y w
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (bound_push v h w _) _
end Fiber
end Tube

end
end MandelbrotArea.Periods.Backward
