module

public import MandelbrotArea.SurgeryEnergyMode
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
# An elementary finite Fejér test for a missing direction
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

@[expose] public def test (n : ℕ) (z : ℂ) :=
  ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+1), z^(i+1)

public lemma prefix_sum (n : ℕ) (v : z ≠ 1) :
    ∑ i ∈ Finset.range (n+1), z^(i+1) =
      z/(1-z) - z^2/(1-z)*z^n := by
  simp only [pow_succ,← Finset.sum_mul,geom_sum_eq v]
  field_simp [sub_ne_zero.mpr v,sub_ne_zero.mpr v.symm]
  ring

public lemma expression (n : ℕ) (v : z ≠ 1) :
    test n z = n * (z/(1-z)) - z^2*(1-z^n)/(1-z)^2 := by
  simp only [test,prefix_sum _ v,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,← Finset.mul_sum,geom_sum_eq v]
  field_simp [sub_ne_zero.mpr v,sub_ne_zero.mpr v.symm]
  ring

public lemma real_part (v : z ≠ 1) :
    (z/(1-z)).re * ‖1-z‖^2 = (1-‖z‖^2)/2 - ‖1-z‖^2/2 := by
  have p := (Complex.normSq_pos.mpr (sub_ne_zero.mpr v.symm)).ne'
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.div_re,
    add_mul,div_mul_cancel₀ _ p,div_mul_cancel₀ _ p]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

public lemma tail (n : ℕ) (u : ‖z‖ ≤ 1) (v : z ≠ 1) :
    ‖z^2*(1-z^n)/(1-z)^2‖ * ‖1-z‖^2 ≤ 2 := by
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr v.symm)
  rw [norm_div,norm_pow,div_mul_cancel₀ _ (sq_pos_of_pos p).ne',norm_mul,norm_pow]
  have k : ‖z^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) u
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) u)).trans
    ((norm_sub_le _ _).trans (by rw [norm_one]; linarith only [k]))

end Angular

end
end MandelbrotArea.Periods.Surgery
