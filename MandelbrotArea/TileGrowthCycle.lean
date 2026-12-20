module

public import MandelbrotArea.TileGrowthProduct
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
# A finite bound on the derivative of a complete return
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- Indices of large tiles among the q consecutive images beginning
with the one containing the critical value. -/
@[expose] public def large (c : ℂ) (q : ℕ) (U : Set ℂ) (t : ℝ) :=
  (Finset.range q).filter fun i ↦ t < width c q U i

public lemma full_turn (h : Level c q U V) (s : InfiniteReturns c)
    (X : x ∈ tile c q U 1) (l : 1 < L) (v : L*t ≤ (L-1)*r) :
    ‖mulAt c x q‖ ≤ L^q * 9^(exceptionalSteps c x q U r t q).card := by
  apply le_of_mul_le_mul_right _ (through h s)
  refine (product h X l v q).trans (mul_le_mul_of_nonneg_left (wrap_width h) ?_)
  have l₀ := zero_lt_one.trans l
  positivity

public lemma absorb (l : 1 < L) (a : 0 < N) (b : (9:ℝ)^3 ≤ L^N)
    (p : N*m ≤ 3*q) : (9:ℝ)^m ≤ L^q := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (pow_nonneg (zero_le_one.trans l.le) q) a.ne',
    ← pow_mul,← pow_mul,mul_comm m N,mul_comm q N]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9) p).trans
    (by rw [pow_mul,pow_mul]; exact pow_le_pow_left₀ (by norm_num) b _)

/-- A finite test at a single level for any prescribed growth rate.
It holds for all starting points of the first image, including all
subsequent returns of the critical value. -/
public theorem cycle (s : InfiniteReturns c) (l : 1 < L) :
    ∃ N : ℕ, ∃ t : ℝ, 0 < N ∧ 0 < t ∧
      ∀ {q : ℕ} {U V : Set ℂ}, Level c q U V → N ≤ q →
        N*(large c q U t).card ≤ q →
        ∀ x ∈ tile c q U 1, ‖mulAt c x q‖ ≤ L^q := by
  let b := (1+L)/2
  have k : 1 < b := by unfold b; linarith only [l]
  have b₀ := zero_lt_one.trans k
  have w : 1 < L/b := (one_lt_div b₀).mpr (by unfold b; linarith only [l])
  obtain ⟨N,B₀⟩ := pow_unbounded_of_one_lt ((9:ℝ)^3) w
  have a : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at B₀)
  obtain ⟨r,p,H⟩ := frequency s N
  let t := (b-1)*r/b
  have e : 0 < t := div_pos (mul_pos (sub_pos.mpr k) p) b₀
  have U₀ : b*t ≤ (b-1)*r := by unfold t; rw [mul_div_cancel₀ _ b₀.ne']
  refine ⟨N,t,a,e,?_⟩
  intro q U V h y j x X
  have D : N*(exceptionalSteps c x q U r t q).card ≤ 3*q := by
    rw [exceptionalSteps,Finset.filter_or]
    refine (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans ?_
    rw [Nat.mul_add]
    unfold large at j
    have z := H x q
    omega
  apply (full_turn h s X k U₀).trans
  apply (mul_le_mul_of_nonneg_left (absorb w a B₀.le D) (pow_nonneg b₀.le q)).trans
  rw [← mul_pow,mul_div_cancel₀ _ b₀.ne']

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
