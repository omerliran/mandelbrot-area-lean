module

public import MandelbrotArea.TraceDifference
public import MandelbrotArea.TraceCollars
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Arbitrarily large periods carry the full mean square obstruction
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm
variable {θ : ℝ}

public lemma finite_vanish (v : Repelling c) (S : Finset ↑centers) :
    Tendsto (fun j ↦ ∑ a ∈ roots j ∩ S, kernel j a (fun z ↦ (c-z)⁻¹)) atTop (𝓝 0) := by
  have b : Tendsto (fun j ↦ ∑ a ∈ S, ‖kernel j a (fun z ↦ (c-z)⁻¹)‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (a:=fun _ ↦ (0:ℝ)) S
      (f:=fun a j ↦ ‖kernel j a (fun z ↦ (c-z)⁻¹)‖)
      (fun a _ ↦ by simpa only [norm_zero] using (kernel_vanish v a).norm)
  refine squeeze_zero_norm (fun j ↦ (norm_sum_le _ _).trans ?_) b
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ ↦ norm_nonneg _)

public theorem remove_finite (h : InfiniteReturns c) (v : Repelling c) (S : Finset ↑centers)
    (p : 0 < θ) (d : θ < 1) :
    ∃ᶠ n : ℕ in atTop, θ*n <
      ∑ j ∈ Finset.range n, ‖∑ a ∈ roots j \ S, kernel j a (fun z ↦ (c-z)⁻¹)‖^2 := by
  have e (j : ℕ) : roots j \ S = roots j \ (roots j ∩ S) := by
    ext a
    simp
  have l (j : ℕ) :
      (∑ a ∈ roots j \ S, kernel j a (fun z ↦ (c-z)⁻¹)) =
       trace (j+1) c - ∑ a ∈ roots j ∩ S, kernel j a (fun z ↦ (c-z)⁻¹) := by
    rw [e,Finset.sum_sdiff_eq_sub Finset.inter_subset_left,cauchy_trace (avoids h _)]
  simp only [l]
  exact perturbed h p d (small_of_tendsto (finite_vanish v S))

public theorem high_periods (h : InfiniteReturns c) (v : Repelling c) (b : ℕ)
    (p : 0 < θ) (d : θ < 1) :
    ∃ᶠ n : ℕ in atTop, θ*n <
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
  have y (j : ℕ) : (roots j).filter (fun a : ↑centers ↦ b < duration a) = roots j \ S := by
    ext a
    simp [e]
  simp only [y]
  exact remove_finite h v S p d

open MeasureTheory

public theorem high_periods_ae :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c → ∀ b : ℕ, ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∃ᶠ n : ℕ in atTop, θ*n <
        ∑ j ∈ Finset.range n,
          ‖∑ a ∈ (roots j).filter (fun a : ↑centers ↦ b < duration a),
            kernel j a (fun z ↦ (c-z)⁻¹)‖^2 := by
  have v : ∀ᵐ c : ℂ ∂volume, c ∉ neutral := by rw [ae_iff]; simpa using neutral_null
  filter_upwards [v] with c q h b θ p d
  exact high_periods h (repelling_of_exceptional h.exceptional_mem q) b p d

end
end MandelbrotArea.Periods.Susceptibility
