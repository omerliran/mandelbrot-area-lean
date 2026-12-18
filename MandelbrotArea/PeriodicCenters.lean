module

public import MandelbrotArea.PeriodicSpikes
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The traces retain arbitrarily large mean square after removing small periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

public theorem robust_spikes (s : InfiniteReturns c) (B : ℝ) {f : ℕ → ℂ}
    (e : Tendsto f atTop (𝓝 0)) :
    ∃ᶠ n : ℕ in atTop, B*n < ∑ j ∈ Finset.range n, ‖trace (j+1) c - f j‖^2 := by
  have t := (small_of_tendsto e).eventually_lt_const zero_lt_one
  apply ((trace_spikes s (2*B+4)).and_eventually (t.and (eventually_gt_atTop 0))).mono
  intro n h
  obtain ⟨a,b,u⟩ := h
  have y : 0 < (n:ℝ) := by exact_mod_cast u
  rw [inv_mul_lt_iff₀ y] at b
  have d := split_total n (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (fun j ↦ trace (j+1) c) f
  linarith only [a,d,b,y]

public theorem center_spikes (s : InfiniteReturns c) (B : ℝ) (b : ℕ) :
    ∃ᶠ n : ℕ in atTop, B*n <
      ∑ j ∈ Finset.range n,
        ‖∑ a ∈ (roots j).filter (fun a : ↑centers ↦ b < duration a),
          kernel j a (fun z ↦ (c-z)⁻¹)‖^2 := by
  let S := (Finset.range b).biUnion roots
  have e (a : ↑centers) : a ∈ S ↔ duration a ≤ b := by
    unfold S
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨j,w,u⟩
      exact le_trans (Nat.le_of_dvd (Nat.succ_pos _) (root_iff.mp u)) (Finset.mem_range.mp w)
    · rw [cycle]
      exact fun t ↦ ⟨index a,Finset.mem_range.mpr t,root_iff.mpr (by rw [cycle])⟩
  have t (j : ℕ) : (roots j).filter (fun a : ↑centers ↦ b < duration a) =
      roots j \ (roots j ∩ S) := by
    ext a
    simp [e]
  have d := robust_spikes s B (finite_vanish (repelling s) S)
  simpa only [t,Finset.sum_sdiff_eq_sub Finset.inter_subset_left,
    ← fun j ↦ cauchy_trace (n:=j) (avoids s _)] using d

end
end MandelbrotArea.Periods.Susceptibility
