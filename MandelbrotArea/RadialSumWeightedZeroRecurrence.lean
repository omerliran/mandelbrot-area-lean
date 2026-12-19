module

public import MandelbrotArea.RadialSumWeightedZeroDominance
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Uniqueness of bounded solutions from two initial values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Zeros

/-- Bounded solutions of the forward equation for the signed dyadic coefficients. -/
public structure Solution (u : ℕ → ℂ) : Prop where
  bounded : ∃ B : ℝ, ∀ m, ‖u m‖ ≤ B
  equation : ∀ m, HasSum (fun k ↦ (C k : ℂ)*u (m+k)) 0

variable {ξ η : ℕ → ℂ}

public theorem Solution.scale (h : Solution ξ) (z : ℂ) : Solution (fun m ↦ z * ξ m) := by
  constructor
  · obtain ⟨B,b⟩ := h.bounded
    refine ⟨‖z‖*B, fun m ↦ ?_⟩
    rw [norm_mul]
    gcongr
    exact b _
  intro m
  simpa only [mul_zero,mul_left_comm z] using (h.equation m).mul_left z

public theorem Solution.sub (h : Solution ξ) (g : Solution η) :
    Solution (fun m ↦ ξ m - η m) := by
  constructor
  · obtain ⟨B,b⟩ := h.bounded
    obtain ⟨D,d⟩ := g.bounded
    exact ⟨B+D,fun m ↦ (norm_sub_le _ _).trans (add_le_add (b _) (d _))⟩
  intro m
  simpa only [sub_zero,mul_sub] using (h.equation m).sub (g.equation m)

public theorem Solution.estimate (h : Solution ξ) (b : ∀ m, ‖ξ m‖ ≤ B) (m : ℕ) :
    (-C 2)*‖ξ (m+2)‖ ≤ (∑' k, |away k|)*B := by
  have a : HasSum (fun k ↦ (away k : ℂ)*ξ (m+k)) (-((C 2 : ℂ)*ξ (m+2))) := by
    refine (show (0:ℂ) - (C 2 : ℂ)*ξ (m+2) = -((C 2 : ℂ)*ξ (m+2)) by ring) ▸ ?_
    refine ((h.equation m).sub (hasSum_ite_eq 2 _)).congr_fun fun k ↦ ?_
    by_cases v : k = 2
    · subst k; simp [away]
    simp [away,v]
  have l := a.norm_le_of_bounded (remainder.abs.hasSum.mul_right B) (fun k ↦ by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (b _) (abs_nonneg _))
  rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs] at l
  exact (mul_le_mul_of_nonneg_right (neg_le_abs _) (norm_nonneg _)).trans l

/-- The first two values determine a bounded solution, without assumptions on
its power series extension outside the closed unit disk. -/
public theorem Solution.unique (h : Solution ξ) (v : volume.real attracting ≤ 1.50714139)
    (a : ξ 0 = 0) (b : ξ 1 = 0) : ∀ m, ξ m = 0 := by
  let M := ⨆ m, ‖ξ m‖
  obtain ⟨B,d⟩ := h.bounded
  have u : ∀ m, ‖ξ m‖ ≤ M :=
    le_ciSup (f:=fun m ↦ ‖ξ m‖) ⟨B,by rintro _ ⟨m,rfl⟩; exact d m⟩
  have s : 0 ≤ ∑' k, |away k| := tsum_nonneg fun _ ↦ abs_nonneg _
  have r := dominant v
  have q := s.trans_lt r
  have t : 0 ≤ M := (norm_nonneg _).trans (u 0)
  have w : M ≤ (∑' k, |away k|)*M/(-C 2) := by
    refine ciSup_le fun m ↦ ?_
    rw [le_div_iff₀ q,mul_comm]
    match m with
    | 0 => simp only [a,norm_zero,mul_zero]; exact mul_nonneg s t
    | 1 => simp only [b,norm_zero,mul_zero]; exact mul_nonneg s t
    | m+2 => exact h.estimate u m
  rw [le_div_iff₀ q,mul_comm] at w
  have e : M ≤ 0 := le_of_not_gt fun p ↦ (mul_lt_mul_of_pos_right r p).not_ge w
  exact fun m ↦ norm_le_zero_iff.mp ((u m).trans e)

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
