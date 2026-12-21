module

public import MandelbrotArea.SurgeryYoungPartition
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

/-!
# A common time scale for two bounded variations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

open Punctures.Contacts

variable {U : ℕ → ℝ} {p : ℝ}

/-- Partition sums of the pth powers of a nonnegative cost. -/
@[expose] public def Variation (J : ℕ → ℕ → ℝ) (p : ℝ) (n : ℕ) (A : ℝ) :=
  Budget (fun i j ↦ (J i j)^p) n A

public lemma power_pace {J' : ℕ → ℕ → ℝ}
    (j₁ : ∀ i j, 0 ≤ J i j) (j₂ : ∀ i j, 0 ≤ J' i j)
    (a : 0 < p) (u : 0 < δ)
    (w : Variation J p n A) (v : Variation J' p n (δ^p)) :
    ∃ U : ℕ → ℝ, U n-U 0 ≤ A+1 ∧
      ∀ i j, i ≤ j → j ≤ n → U i ≤ U j ∧ J i j ≤ pace U p⁻¹ i j ∧
        J' i j ≤ δ*pace U p⁻¹ i j := by
  let Y (i j) := (J i j)^p + (J' i j/δ)^p
  have b : Budget Y n (A+1) := by
    intro m f z h
    unfold Y
    rw [Finset.sum_add_distrib]
    apply add_le_add (w _ _ z h)
    simp_rw [Real.div_rpow (j₂ _ _) u.le,← Finset.sum_div]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos u p),one_mul]
    exact v m f z h
  obtain ⟨U,y,h⟩ := b.potential
  refine ⟨U,y,?_⟩
  intro i j e f
  have r := h i j e f
  have s := j₁ i j
  have t := div_nonneg (j₂ i j) u.le
  have z : J i j ^ p ≤ U j - U i :=
    (le_add_of_nonneg_right (Real.rpow_nonneg t p)).trans r
  have x : (J' i j/δ)^p ≤ U j-U i :=
    (le_add_of_nonneg_left (Real.rpow_nonneg s p)).trans r
  refine ⟨sub_nonneg.mp ((Real.rpow_nonneg s p).trans z),?_,?_⟩
  · have W := Real.rpow_le_rpow (Real.rpow_nonneg s p) z (inv_pos.mpr a).le
    rwa [Real.rpow_rpow_inv s a.ne'] at W
  have W := Real.rpow_le_rpow (Real.rpow_nonneg t p) x (inv_pos.mpr a).le
  rw [Real.rpow_rpow_inv t a.ne'] at W
  exact (div_le_iff₀' u).mp W
end Young

end
end MandelbrotArea.Periods.Surgery
