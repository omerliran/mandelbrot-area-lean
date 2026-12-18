module

public import MandelbrotArea.SurgeryNear
public import MandelbrotArea.ContactFejer
import Mathlib.Analysis.SpecificLimits.Basic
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
# Detection in linearly many moments via geometric weights
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector

open Renorm.Visits.LocalSize

variable {t : Fin k → ℂ}

public lemma geometric_drift (u : ∀ i < m, ‖∑ x, t x ^ (i+1)‖ ≤
    4*(n:ℝ)*(1/2)^(i+1)) (j : ℕ) (d : j ≤ m) :
    ∑ x, (Visits.LocalSize.drift (t x) j).re ≤ 4*(n:ℝ) := by
  unfold Visits.LocalSize.drift
  rw [← Complex.re_sum,Finset.sum_comm]
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range j) (g:=fun i ↦
    4*(n:ℝ)*(1/2)^(i+1)) (fun i h ↦ u i ((Finset.mem_range.mp h).trans_le d))).trans ?_
  simp only [pow_succ,← Finset.mul_sum,← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_left (sum_geometric_two_le j) (Nat.cast_nonneg (α:=ℝ) n)]

/-- Retain the decay of the low frequencies when using the Fejér kernel.
A list with at most n terms and one point at 1 has a large moment among
its first 10 n terms, relative to the geometric envelope. -/
public theorem geometric_peak (l : k ≤ n) (u : ∀ x, ‖t x‖ ≤ 1) (a : Fin k)
    (d : t a = 1) :
    ∃ i < 10*n, 4*(n:ℝ)*(1/2)^(i+1) < ‖∑ x, t x^(i+1)‖ := by
  by_contra! v
  let M := 10*n
  have p : 0 < n := ((Nat.zero_le a.val).trans_lt a.isLt).trans_le l
  have w : M-1+1 = M := by unfold M; omega
  have h := (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun x ↦ ‖1+Visits.LocalSize.drift (t x) (M-1)‖^2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ a)).trans (Finset.sum_le_sum fun x _ ↦ fejer (u x) (M-1))
  rw [d,drift_one,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),w,Finset.sum_comm] at h
  have y : (1+((M-1:ℕ):ℝ)) = M := by exact_mod_cast (show 1+(M-1) = M by omega)
  rw [y] at h
  have e := h.trans (Finset.sum_le_sum (g:=fun _ ↦ 9*(n:ℝ)) (by
    intro i hi
    have r : i ≤ M := (Finset.mem_range.mp hi).le
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
      Finset.card_univ,Fintype.card_fin,← Finset.mul_sum]
    linarith only [geometric_drift v i r,show (k:ℝ) ≤ n by exact_mod_cast l]))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
  unfold M at e
  push_cast at e
  have r : (0:ℝ) < n := by exact_mod_cast p
  nlinarith only [e,sq_pos_of_pos r]

end Detector

end
end MandelbrotArea.Periods.Surgery
