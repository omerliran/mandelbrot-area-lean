module

public import MandelbrotArea.TileGrowthBlocks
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
# A multiplicative estimate for nested levels
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

variable {P Q : Set ℂ}

@[expose] public def fraction (c : ℂ) (q : ℕ) (U : Set ℂ) (t : ℝ) : ℝ :=
  (large c q U t).card / (q : ℝ)

public lemma at_most_one (c : ℂ) (q : ℕ) (U : Set ℂ) (t : ℝ) :
    fraction c q U t ≤ 1 := by
  by_cases e : q = 0
  · simp [fraction,e]
  have h := Finset.card_filter_le (Finset.range q) (fun i ↦ t < width c q U i)
  rw [Finset.card_range] at h
  rw [fraction,div_le_iff₀ (by positivity : 0 < (q:ℝ)),one_mul]
  exact_mod_cast h

/-- At any finer multiple, the proportion of large tiles is bounded
by the product of two proportions, at different size thresholds. -/
public theorem multiply (h : Level c q U V) (p : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} {P Q : Set ℂ}, Level c n P Q → q ∣ n →
      fraction c n P t ≤ fraction c q U t * fraction c n P r := by
  obtain ⟨r,l,F⟩ := spread p q
  refine ⟨r,l,?_⟩
  intro n P Q g d
  have H : (large c n P t).card*q ≤ (large c q U t).card*(large c n P r).card := by
    apply blocks _ _ _ h.pos d
    · intro i a
      obtain ⟨I,J⟩ := Finset.mem_filter.mp a
      exact ⟨Finset.mem_range.mp I,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt i h.pos),J.trans_le (projection h g d i)⟩⟩
    intro i a j b M Z
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,F g M Z (Finset.mem_filter.mp a).2⟩
  have p₀ : 0 < (q:ℝ) := by exact_mod_cast h.pos
  have p₁ : 0 < (n:ℝ) := by exact_mod_cast g.pos
  unfold fraction
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right p₁,div_mul_eq_mul_div,le_div_iff₀ p₀]
  exact_mod_cast H

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
