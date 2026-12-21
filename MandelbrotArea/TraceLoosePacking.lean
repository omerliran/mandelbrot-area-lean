module

public import MandelbrotArea.TraceLooseRecords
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

/-!
# A packing bound for contracting times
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
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public lemma packing (a : 0 < R) :
    ∃ K : ℕ, ∀ (S : Finset ℕ) (x : ℕ → ℂ),
      (∀ i ∈ S, ‖x i‖ ≤ 3) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → R ≤ dist (x j) (x i)) → S.card ≤ K := by
  obtain ⟨T,f,w⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:ℂ) 3).totallyBounded (R/2) (by positivity)
  refine ⟨f.toFinset.card,?_⟩
  intro S x v s
  have A (i : ℕ) : ∃ y : ℂ, i ∈ S → y ∈ T ∧ dist (x i) y < R/2 := by
    by_cases b : i ∈ S
    · obtain ⟨y,t⟩ := mem_iUnion.mp (w (mem_closedBall_zero_iff.mpr (v i b)))
      obtain ⟨p,r⟩ := mem_iUnion.mp t
      exact ⟨y,fun _ ↦ ⟨p,mem_ball.mp r⟩⟩
    exact ⟨0,fun d ↦ (b d).elim⟩
  choose g h using A
  have B (i : ℕ) (u : i ∈ S) (j : ℕ) (q : j ∈ S) (e : g i = g j) : ¬i < j := by
    intro y
    have r := (h i u).2
    rw [e] at r
    linarith only [(h j q).2,r,s i u j q y,dist_triangle_right (x j) (x i) (g j)]
  apply Finset.card_le_card_of_injOn g
  · exact fun i u ↦ f.mem_toFinset.mpr (h i u).1
  intro i u j q e
  exact le_antisymm (not_lt.mp (B j q i u e.symm)) (not_lt.mp (B i u j q e))

@[expose] public def weighted (L : ℝ) (c z : ℂ) (i : ℕ) :=
  L^i * ‖mulAt c z i‖

public lemma late (b : Clear c z n δ) (d : 0 < δ) (p : 1 < L)
    (y : i ≤ n) (t : TopAt (weighted L c z) n i) (a : i+j ≤ n) :
    ‖mulAt c ((quad c)^[i] z) j‖ ≤ L⁻¹ ^ j := by
  have W := t (i+j) (by omega) a
  have Y := nonzero d (show Clear c z i δ from fun k r ↦ b k (r.trans_le y))
  have l := zero_lt_one.trans p
  unfold weighted at W
  rw [chain,pow_add] at W
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos l i) Y)
  linarith only [W]
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
