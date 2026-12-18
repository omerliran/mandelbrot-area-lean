module

public import MandelbrotArea.SurgeryEnergyMoments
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
# Moving the logarithmic pole outside the disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}


public lemma identity (α : ℝ) (x y : ℂ) :
    ‖1-(α:ℂ)*x*conj y‖^2 = α*‖x-y‖^2 + (1-α*‖x‖^2)*(1-α*‖y‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_mul,
    Complex.normSq_conj,Complex.normSq_one,one_mul,Complex.conj_re,Complex.normSq_ofReal]
  rw [mul_assoc (α:ℂ)]
  simp [Complex.mul_re]
  ring

public lemma scaled (p : 0 ≤ α) (q : α ≤ 1) (u : ‖x‖ ≤ 1) :
    α * ‖x‖^2 ≤ 1 :=
  (mul_le_of_le_one_right p (by simpa using pow_le_pow_left₀ (norm_nonneg x) u 2)).trans q

public lemma pair (p : 0 < α) (q : α < 1) (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) (d : x ≠ y) :
    Real.log ‖x-y‖ + kernel α x y ≤ -(Real.log α)/2 := by
  have w := norm_pos_iff.mpr (sub_ne_zero.mpr d)
  have t : α * ‖x-y‖^2 ≤ ‖1-(α:ℂ)*x*conj y‖^2 := by
    rw [identity]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (scaled p.le q.le u))
      (sub_nonneg.mpr (scaled p.le q.le v)))
  have k := Real.log_le_log (mul_pos p (sq_pos_of_pos w)) t
  rw [Real.log_mul p.ne' (sq_pos_of_pos w).ne',Real.log_pow,Real.log_pow] at k
  norm_num at k
  rw [kernel]
  linarith only [k]

public lemma diagonal (p : 0 ≤ α) (q : α < 1) (u : ‖x‖ ≤ 1) :
    kernel α x x ≤ -Real.log (1-α) := by
  rw [kernel,neg_le_neg_iff]
  apply Real.log_le_log (sub_pos.mpr q)
  have k : ‖(α:ℂ)*x*conj x‖ ≤ α := by
    rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    exact (mul_le_of_le_one_right (by positivity) u).trans (mul_le_of_le_one_right p u)
  exact (sub_le_sub_left k 1).trans (by
    simpa using norm_sub_norm_le (1:ℂ) ((α:ℂ)*x*conj x))

end Energy

end
end MandelbrotArea.Periods.Surgery
