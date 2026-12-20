module

public import MandelbrotArea.TileGrowthWidth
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

/-!
# Telescope diameter comparisons along a critical segment
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- The only exceptional positions are large pieces and close visits
to zero. These are counted separately by the cycle estimate. -/
@[expose] public def exceptionalSteps (c x : ℂ) (q : ℕ) (U : Set ℂ) (r t : ℝ) (n : ℕ) :=
  (Finset.range n).filter fun i ↦ t < width c q U i ∨ ‖(quad c)^[i] x‖ ≤ r

public lemma product (h : Level c q U V) (X : x ∈ tile c q U 1)
    (l : 1 < L) (v : L*t ≤ (L-1)*r) (n : ℕ) :
    ‖mulAt c x n‖ * width c q U 0 ≤
      L^n * 9^(exceptionalSteps c x q U r t n).card * width c q U n := by
  have L₀ := zero_lt_one.trans l
  induction n with
  | zero => simp [mulAt,orbit,exceptionalSteps]
  | succ n ih =>
    have Y := tile_add X n
    have W := follows (c:=c) (q:=q) (U:=U) (n+1)
    have C := tile_compact h (n+1)
    have B₀ := (tile_compact h (n+1+1)).isBounded
    have D : ‖mulAt c x (n+1)‖ = 2*‖(quad c)^[n] x‖*‖mulAt c x n‖ := by
      simp only [mulAt,orbit,(state c x n).1,norm_mul,Complex.norm_ofNat]
    have H := mul_le_mul_of_nonneg_left ih
      (show 0 ≤ 2*‖(quad c)^[n] x‖ by positivity)
    have A : 0 ≤ L^n * 9^(exceptionalSteps c x q U r t n).card := by positivity
    rw [D,mul_assoc,pow_succ]
    apply H.trans
    by_cases E : t < width c q U n ∨ ‖(quad c)^[n] x‖ ≤ r
    · have J : (exceptionalSteps c x q U r t (n+1)).card =
          (exceptionalSteps c x q U r t n).card + 1 := by
        rw [exceptionalSteps,Finset.range_add_one,Finset.filter_insert,ite_eq_left E,
          Finset.card_insert_of_notMem (by simp)]
        rfl
      have U₀ : 2*‖(quad c)^[n] x‖ * width c q U n ≤
          L * (9 * width c q U (n+1)) :=
        (coarse C (tile_conn h _) Y W B₀).trans
          (le_mul_of_one_le_left (mul_nonneg (by norm_num) diam_nonneg) l.le)
      rw [J,pow_succ]
      convert mul_le_mul_of_nonneg_left U₀ A using 1 <;> ring
    · obtain ⟨e,u⟩ := not_or.mp E
      have M := (mul_le_mul_of_nonneg_left (not_lt.mp e) L₀.le).trans
        (v.trans (mul_le_mul_of_nonneg_left (lt_of_not_ge u).le (sub_nonneg.mpr l.le)))
      have U₀ : 2*‖(quad c)^[n] x‖ * width c q U n ≤ L * width c q U (n+1) :=
        fine C Y W B₀ l M
      have J : exceptionalSteps c x q U r t (n+1) = exceptionalSteps c x q U r t n := by
        rw [exceptionalSteps,Finset.range_add_one,Finset.filter_insert,ite_eq_right E]
        rfl
      rw [J]
      convert mul_le_mul_of_nonneg_left U₀ A using 1 <;> ring

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
