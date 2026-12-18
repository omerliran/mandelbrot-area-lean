module

public import MandelbrotArea.RimReturnGapRetained
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Separation of all preceding critical values at a derivative record
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

public lemma start_guard (s : NoShort c n) : Guarded c c n := by
  intro i b
  refine ⟨by rw [dist_self]; exact dist_nonneg,?_⟩
  have t := point_nonzero (show mulAt c c n ≠ 0 from s.nonzero) i b
  rw [iterate_succ_apply',quad]
  exact fun e ↦ t (sq_eq_zero_iff.mp (add_right_cancel (e.trans (zero_add c).symm)))

public theorem critical_spread (s : NoShort c n)
    (t : ∀ l < n, d ≤ dist (critical l c) (critical n c))
    (l : i < n) (b : j ≤ n) (e : i ≠ j) :
    d * ‖dyn c i‖ ≤ 12*price*‖dyn c n‖ * dist (critical i c) (critical j c) := by
  have T := price_pos
  by_cases p : 0 < d
  · obtain ⟨g,h,w,y,r⟩ := protected_size s p (start_guard s) (critical_eq n c).symm
      (fun l b ↦ by rw [← critical_eq]; exact t l b)
    have r' : d ≤ ‖mulAt c (g 0) n‖ * ‖deriv g 0‖ * price := by rw [y]; exact r
    have H := h.spread w s p r' l b e
    rw [y,← critical_eq,← critical_eq] at H
    exact H
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt p) (norm_nonneg _)).trans
    (by positivity)

/-- The nearest earlier critical value distance divided by the derivative
cannot subsequently rise by more than a uniform factor. -/
public theorem normalized (s : NoShort c n)
    (u : Visits.Near c n n k) (v : Visits.Near c i i j) (l : i < n) :
    dist (critical k c) (critical n c) / ‖dyn c n‖ ≤
      12*price * (dist (critical j c) (critical i c) / ‖dyn c i‖) := by
  have h := critical_spread s u.2 l (v.1.trans l).le v.1.ne'
  rw [dist_comm (critical i c)] at h
  rw [← mul_div_assoc,div_le_div_iff₀ (norm_pos_iff.mpr s.nonzero)
    (norm_pos_iff.mpr (s.weaken l.le).nonzero)]
  linarith only [h]

public theorem low_spread (s : NoShort c n) (h : Low c A n)
    (t : ∀ l < n, d ≤ dist (critical l c) (critical n c))
    (l : i < n) (b : j ≤ n) (e : i ≠ j) :
    d ≤ 12*price*A * dist (critical i c) (critical j c) := by
  have T := price_pos
  have G := critical_spread s t l b e
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s.weaken l.le).nonzero)
  linarith only [G,mul_le_mul_of_nonneg_right (h i l.le)
    (mul_nonneg T.le (dist_nonneg (x:=critical i c) (y:=critical j c)))]

public theorem critical_area (s : NoShort c n) (p : 0 ≤ d)
    (t : ∀ l < n, d ≤ dist (critical l c) (critical n c))
    (y : dist (critical n c) a₀ ≤ R) (v : ∀ i ∈ I, i < n ∧ dist (critical i c) a₀ ≤ R) :
    ∑ i ∈ I, (d * ‖dyn c i‖)^2 ≤ (48*price*‖dyn c n‖*R)^2 := by
  let B := 12*price*‖dyn c n‖
  have L : 0 ≤ B := by unfold B; have := price_pos; positivity
  rw [show 48*price*‖dyn c n‖*R = 4*B*R by unfold B;ring]
  refine pack (X:=fun i ↦ critical i c - a₀) (dist_nonneg.trans y) L
    (fun _ _ ↦ by positivity) (fun i m ↦ by rw [← dist_eq_norm];exact (v i m).2) ?_ ?_
  · intro i m
    obtain ⟨F,T⟩ := v i m
    apply (critical_spread s t F le_rfl F.ne).trans
    have H := dist_triangle_right (critical i c) (critical n c) a₀
    exact (mul_le_mul_of_nonneg_left (show dist (critical i c) (critical n c) ≤ 2*R by
      linarith only [H,T,y]) L).trans_eq (by ring)
  intro i m j q e
  rw [dist_sub_right]
  exact critical_spread s t (v i m).1 (v j q).1.le e

public theorem low_count (s : NoShort c n) (h : Low c A n) (p : 0 ≤ d)
    (t : ∀ l < n, d ≤ dist (critical l c) (critical n c))
    (y : dist (critical n c) a₀ ≤ R) (v : ∀ i ∈ I, i < n ∧ dist (critical i c) a₀ ≤ R) :
    I.card*d^2 ≤ (48*price*A*R)^2 := by
  have L := norm_pos_iff.mpr s.nonzero
  have E := critical_area s p t y v
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos L)
  rw [mul_assoc,← mul_pow,← nsmul_eq_mul,← Finset.sum_const]
  calc
    _ ≤ ∑ i ∈ I, (A * (d * ‖dyn c i‖))^2 := by
      refine Finset.sum_le_sum fun i m ↦ pow_le_pow_left₀ (by positivity) ?_ 2
      linarith only [mul_le_mul_of_nonneg_left (h i (v i m).1.le) p]
    _ = A^2 * ∑ i ∈ I, (d * ‖dyn c i‖)^2 := by simp_rw [mul_pow,Finset.mul_sum]
    _ ≤ A^2 * (48*price*‖dyn c n‖*R)^2 := mul_le_mul_of_nonneg_left E (sq_nonneg _)
    _ = _ := by ring

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
