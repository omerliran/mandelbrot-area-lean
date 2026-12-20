module

public import MandelbrotArea.TileGrowthCycle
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
# Using one level for all times
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

public lemma initial_bound (h : Level c q U V) (X : x ∈ tile c q U 1) (n : ℕ) :
    ‖mulAt c x n‖ ≤ 4^n := by
  have b : ∀ n, ‖point c x n‖ ≤ 2 := (tile_test h h.pos).sub X
  induction n with
  | zero => simp [mulAt,orbit]
  | succ n ih =>
    have D : ‖mulAt c x (n+1)‖ = 2*‖point c x n‖*‖mulAt c x n‖ := by
      simp only [mulAt,orbit,(state c x n).1,norm_mul,Complex.norm_ofNat,point]
    rw [D,pow_succ']
    exact mul_le_mul (by linarith only [b n]) ih (norm_nonneg _) (by norm_num)

public theorem iterate_cycles (h : Level c q U V) (l : 1 < L)
    (w : ∀ x ∈ tile c q U 1, ‖mulAt c x q‖ ≤ L^q) (n : ℕ) (X : x ∈ tile c q U 1) :
    ‖mulAt c x n‖ ≤ 4^q * L^n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases lt_or_ge n q with u|u
    · exact (initial_bound h X n).trans
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) u.le).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l.le)))
    have v := h.pos
    have k := ih (n-q) (by omega) (tile_next 1 X)
    have m := mul_le_mul k (w x X) (norm_nonneg _) (by have := zero_lt_one.trans l; positivity)
    rw [mul_assoc ((4:ℝ)^q),← pow_add,Nat.sub_add_cancel u] at m
    have z := NeutralCycle.weight_add c x (n-q) q
    rw [Nat.sub_add_cancel u] at z
    rw [z,norm_mul]
    exact m

/-- A single usable level gives a rate bound for all times. -/
public theorem finite_test (s : InfiniteReturns c) (l : 1 < L) :
    ∃ N : ℕ, ∃ t : ℝ, 0 < N ∧ 0 < t ∧
      ∀ {q : ℕ} {U V : Set ℂ}, Level c q U V → N ≤ q →
        N*(large c q U t).card ≤ q → ∀ n, ‖dyn c n‖ ≤ 4^q*L^n := by
  obtain ⟨N,t,a,b,F⟩ := cycle s l
  exact ⟨N,t,a,b,fun h u d n ↦ iterate_cycles h l (F h u d) n (first h)⟩

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
