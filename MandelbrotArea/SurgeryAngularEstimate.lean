module

public import MandelbrotArea.SurgeryAngularTest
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
# An angular upper bound away from the marked direction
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


public lemma coarse (n : ℕ) (u : ‖z‖ ≤ 1) : (test n z).re ≤ (n:ℝ)^2 := by
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _k ∈ Finset.range n, (n:ℝ))
  · apply Finset.sum_le_sum
    intro k h
    apply (norm_sum_le _ _).trans
    apply le_trans (b:=∑ _i ∈ Finset.range (k+1), (1:ℝ))
    · exact Finset.sum_le_sum fun i _ ↦ by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) u
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast Nat.succ_le_iff.mpr (Finset.mem_range.mp h)
  simp [sq]

public lemma pointwise (n : ℕ) (u : ‖z‖ ≤ 1) (v : z ≠ 1) :
    ((test n z).re + n/2)*‖1-z‖^2 ≤ n*((1-‖z‖^2)/2) + 2 := by
  have t := mul_le_mul_of_nonneg_right
    (neg_le_abs (z^2*(1-z^n)/(1-z)^2).re |>.trans (Complex.abs_re_le_norm _))
    (sq_nonneg ‖1-z‖)
  rw [expression n v,Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im]
  linarith only [t,tail n u v,congrArg (fun w : ℝ ↦ (n:ℝ)*w) (real_part v)]

public lemma far (u : ‖z‖ ≤ 1) (h : 16 ≤ (n:ℝ)*‖1-z‖^2) :
    (test n z).re ≤ -(3*n/8:ℝ) + (n:ℝ)^2 * (1-‖z‖^2)/32 := by
  have v : z ≠ 1 := by rintro rfl; norm_num at h
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr v.symm)
  have q : 0 ≤ 1-‖z‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) u)
  have a := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (n:ℝ)*((1-‖z‖^2)/2) + 2 by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  linarith only [a,pointwise n u v]

end Angular

end
end MandelbrotArea.Periods.Surgery
