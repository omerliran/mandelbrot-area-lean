module

public import MandelbrotArea.SurgeryAngularMean
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# One angular moment through the chosen order detects the sparse cell
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Angular

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd Energy

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}

variable {N : ℕ}


public lemma small (w : ‖x‖ = 1) (j : 0 < N)
    (h : ∀ i, 0 < i → i ≤ N →
      4*N*‖Energy.moment J (times n) (coordinate c D) i‖ < Layer.mass n J) :
    4*N*‖mean c n D J N x‖ < (N:ℝ)^2 * Layer.mass n J := by
  have p : (0:ℝ) ≤ 4*N := by positivity
  rw [expand]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) p).trans_lt
  rw [Finset.mul_sum]
  apply lt_of_lt_of_eq (b:=∑ _k ∈ Finset.range N, (N:ℝ)*Layer.mass n J)
  · apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr j.ne')
    intro k y
    have l := Finset.mem_range.mp y
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) p).trans_lt
    rw [Finset.mul_sum]
    apply lt_of_lt_of_le (b:=∑ _i ∈ Finset.range (k+1), Layer.mass n J)
    · apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      intro i a
      rw [norm_mul,norm_pow,w,one_pow,one_mul]
      exact h _ (Nat.succ_pos _) ((Finset.mem_range.mp a).trans_le (Nat.succ_le_iff.mpr l))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_iff.mpr l))
      (Layer.mass_nonneg _ _)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

public theorem exists_mode (s : c ∉ attracting) (v : J ⊆ Circuit.near c n D)
    (w : ‖x‖ = 1) (j : 0 < N)
    (k : N * radial c n D J ≤ Layer.mass n J)
    (h : 32*N*cellMass c n D J N x ≤ Layer.mass n J) :
    ∃ i, 0 < i ∧ i ≤ N ∧ Layer.mass n J ≤
      4*N*‖Energy.moment J (times n) (coordinate c D) i‖ := by
  by_contra! e
  have r := mul_le_mul_of_nonneg_left (negative s v w j k h) (show 0 ≤ (4:ℝ)*N by positivity)
  linarith only [small w j e,r]

end Angular

end
end MandelbrotArea.Periods.Surgery
