module

public import MandelbrotArea.SparseGrowthAlgebra
import Mathlib.Tactic.TFAE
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bounding the initial expansion by the square of a single earlier derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparseGrowth
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward.Rings Renorm.Recurrence SparsePole Surgery.RootFloor
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}
variable {h N : ℕ} {D W E : ℝ} {f₀ : ℕ → ℝ}

public lemma term (s : InfiniteReturns c) (g : i < n) (u : ‖dyn c i‖ ≤ D) :
    ‖dyn c i‖/‖critical i c‖ ≤ 2*((n:ℝ)+1)^3*D^2 := by
  have q := norm_ne_zero_iff.mpr (s.no_center i)
  have w := norm_ne_zero_iff.mpr (s.nonzero i)
  have h : ‖dyn c i‖/‖critical i c‖ = 2*‖dyn c (i+1)‖⁻¹ * ‖dyn c i‖^2 := by
    rw [Rescaling.critical_step]
    field_simp
  rw [h]
  have a := (no_short s (i+1)).inverse
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (a.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (show i+1 ≤ n from g) 1) _)) (by norm_num))
    (pow_le_pow_left₀ (norm_nonneg _) u _) (sq_nonneg _) (by positivity)

public theorem first_max (s : InfiniteReturns c) (p : 0 < h) (l : h ≤ n) :
    ∃ i < h, 1+expansion c 0 h ≤
      (1+(n:ℝ)*(2*((n:ℝ)+1)^3))*‖dyn c i‖^2 := by
  obtain ⟨i,a,F⟩ := Finset.exists_max_image (range h) (fun j ↦ ‖dyn c j‖)
    ⟨0,Finset.mem_range.mpr p⟩
  have q : 1 ≤ ‖dyn c i‖ := by
    simpa only [dyn,orbit,mulAt,norm_one] using F 0 (Finset.mem_range.mpr p)
  refine ⟨i,Finset.mem_range.mp a,?_⟩
  rw [expansion,Nat.Ico_zero_eq_range,add_mul,one_mul,mul_assoc (n:ℝ)]
  apply add_le_add (one_le_pow₀ q)
  have t := Finset.sum_le_card_nsmul (range h) (fun j ↦ ‖dyn c j‖/‖critical j c‖)
    (2*((n:ℝ)+1)^3*‖dyn c i‖^2) (fun j g ↦ term s ((Finset.mem_range.mp g).trans_le l) (F j g))
  rw [nsmul_eq_mul,Finset.card_range] at t
  exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity))
end SparseGrowth
end
end MandelbrotArea.Periods
