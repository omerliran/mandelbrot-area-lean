module

public import MandelbrotArea.GuardedReturns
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
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform bound for the sum of the squared return derivatives on any relative disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

public lemma density_lower (p : 0 < B) (l : ‖critical j c‖ ≤ B) :
    ‖dyn c (j+1)‖ ≤ 4 * B^2 * density c B j := by
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,density,
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  have t := pow_le_pow_left₀ (norm_nonneg _) l 3
  linarith only [mul_le_mul_of_nonneg_right t (norm_nonneg (dyn c j)),
    mul_le_mul_of_nonneg_right l (show 0 ≤ B^2 * ‖dyn c j‖ by positivity)]

namespace Guarded

variable (h : Guarded c i κ β) (s : InfiniteReturns c)
include h s

public theorem sum (a : 0 < L) (u : ∀ j ∈ I, j < i)
    (b : ∀ j ∈ I, ‖critical j c‖ ≤ L * ‖critical i c‖) :
    mass c i κ β ^ 8 * ∑ j ∈ I, ‖dyn c (j+1)‖^2 ≤ 1775616*L^4 := by
  have p := norm_pos_iff.mpr (s.no_center i)
  have m := h.positive
  have k : I ⊆ Finset.range i := fun j t ↦ Finset.mem_range.mpr (u j t)
  have y := (Finset.sum_le_sum_of_subset_of_nonneg k (fun _ _ _ ↦ sq_nonneg _)).trans
    (h.control _ (mul_pos a p))
  apply le_trans _ ((mul_le_mul_of_nonneg_left y (show 0 ≤ (4*L^2)^2 by positivity)).trans_eq
    (show (4*L^2)^2*110976 = 1775616*L^4 by ring))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j t ↦ ?_
  rw [show mass c i κ β ^ 8 = (mass c i κ β ^ 4)^2 by ring,← mul_pow,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  linarith only [mul_le_mul_of_nonneg_left (density_lower (mul_pos a p) (b j t))
    (show 0 ≤ mass c i κ β ^ 4 by positivity)]

public theorem count (a : 0 < L) (u : ∀ j ∈ I, j < i)
    (b : ∀ j ∈ I, ‖critical j c‖ ≤ L * ‖critical i c‖)
    (p : 0 < η) (v : ∀ j ∈ I, η ≤ ‖dyn c (j+1)‖) :
    mass c i κ β ^ 8 * (I.card * η^2) ≤ 1775616*L^4 := by
  have e : (I.card:ℝ)*η^2 ≤ ∑ j ∈ I, ‖dyn c (j+1)‖^2 := by
    simpa using Finset.sum_le_sum (fun j t ↦ pow_le_pow_left₀ p.le (v j t) 2)
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans (h.sum s a u b)

end Guarded

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
