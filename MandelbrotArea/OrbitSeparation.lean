module

public import MandelbrotArea.BranchVariation
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
A period-dependent lower bound on the smallest nonzero
critical orbit point at a center. Start after the closest return
and use the elementary Lipschitz bound up to the actual period.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a : ℂ} {n i k : ℕ}

public lemma shift_gap (h : Post a n n) (v : k+1+i ≤ n) :
    ‖critical (k+1+i) a - critical i a‖ ≤ 4^i * ‖critical k a‖^2 := by
  induction i with
  | zero => simp [critical]
  | succ i ih =>
    have e : ‖critical (k+1+i) a + critical i a‖ ≤ 4 := by
      refine (norm_add_le _ _).trans ?_
      linarith [h.bounded (k+1+i) (by omega),h.bounded i (by omega)]
    rw [← Nat.add_assoc]
    change ‖(critical (k+1+i) a ^ 2 + a) - (critical i a ^ 2 + a)‖ ≤ _
    rw [add_sub_add_right_eq_sub,
      sq_sub_sq,norm_mul,pow_succ]
    have w := ih (by omega)
    linarith [mul_le_mul e w (norm_nonneg _) (by norm_num)]

public theorem gap (p : critical n a = 0) (h : ∀ j < n, critical j a ≠ 0) (u : i < n) :
    (1/4:ℝ)^n ≤ ‖critical i a‖ := by
  obtain ⟨k,l,m⟩ := Finset.exists_min_image (Finset.range n) (fun j ↦ ‖critical j a‖)
      ⟨i,Finset.mem_range.mpr u⟩
  have e := Finset.mem_range.mp l
  have v := shift_gap (k := k) (i := n-(k+1)) (Post.of_center p h) (by omega)
  rw [Nat.add_sub_of_le e,p,zero_sub,norm_neg] at v
  have s := (m _ (Finset.mem_range.mpr (by omega : n-(k+1) < n))).trans
    (v.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 4) (Nat.sub_le _ _)) (sq_nonneg _)))
  refine le_trans ?_ (m _ (Finset.mem_range.mpr u))
  rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (h k e))
  linarith

public lemma gap_at_base (p : critical n a = 0) (h : ∀ j < n, critical j a ≠ 0)
    (l : 0 < i) (u : i ≤ n) :
    (1/16:ℝ)^(n+1) ≤ ‖a - critical i a‖ := by
  cases i with
  | zero => omega
  | succ i =>
    rw [critical,show a - (critical i a ^ 2 + a) = -(critical i a^2) by ring,
      norm_neg,norm_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (gap p h u) 2)
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)

end
end MandelbrotArea.Rigidity
