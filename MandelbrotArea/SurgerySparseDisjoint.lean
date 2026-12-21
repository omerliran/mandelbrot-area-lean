module

public import MandelbrotArea.SurgerySparseLocal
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

/-!
# Disjoint intervals collect the reciprocal weights of sparse times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


@[expose] public def apart (I : Finset ℕ) (q : ℕ) :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → i+q ≤ j

public lemma apart.disjoint {I : Finset ℕ} (h : apart I (2*m+1)) :
    (I : Set ℕ).PairwiseDisjoint (fun i ↦ interval i m) := by
  intro i v j u y
  apply Finset.disjoint_left.mpr
  intro t w a
  have b := Finset.mem_Icc.mp w
  have d := Finset.mem_Icc.mp a
  rcases lt_or_gt_of_ne y with l|l
  · have e := h i v j u l
    omega
  have e := h j u i v l
  omega

public lemma collected {I : Finset ℕ}
    (h : apart I (2*m+1)) (J : ∀ i ∈ I, m ≤ i ∧ i ≤ n)
    (f : ∀ i ≥ m, A * ‖dyn c i‖⁻¹ < ∑ j ∈ interval i m, ‖dyn c j‖⁻¹) :
    A * (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ Renorm.weights c (n+m) := by
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=I) (fun i l ↦ (f i (J i l).1).le)).trans
  rw [← Finset.sum_biUnion h.disjoint]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro t y
  obtain ⟨i,v,w⟩ := Finset.mem_biUnion.mp y
  have u := Finset.mem_Icc.mp w
  have j := J i v
  exact Finset.mem_range.mpr (by omega)

public lemma collect {I : Finset ℕ} (h : apart I (2*m+1)) (J : ∀ i ∈ I, i ≤ n)
    (f : ∀ i ≥ m, A * ‖dyn c i‖⁻¹ < ∑ j ∈ interval i m, ‖dyn c j‖⁻¹) (p : 0 < A) :
    (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤
      Renorm.weights c (n+m) / A + Renorm.weights c m := by
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i ↦ m ≤ i)]
  apply add_le_add
  · rw [le_div_iff₀ p,mul_comm]
    exact collected (fun i v j w ↦ h i (Finset.mem_filter.mp v).1 j (Finset.mem_filter.mp w).1)
      (fun i v ↦ ⟨(Finset.mem_filter.mp v).2,J i (Finset.mem_filter.mp v).1⟩) f
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro i y
  have v := (Finset.mem_filter.mp y).2
  exact Finset.mem_range.mpr (by omega)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
