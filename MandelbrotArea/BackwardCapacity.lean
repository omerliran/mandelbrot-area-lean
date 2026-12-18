module

public import MandelbrotArea.BackwardAccount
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
# An explicit inverse disk for arbitrary orbit segments
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

public theorem below_account (s : Regular c n) (t : (quad c)^[n] z = w)
    (p : ∀ i < n, 0 < ‖(quad c)^[i] z‖) (r0 : 0 ≤ R)
    (e : shell w R * account c z n < 1) :
    ∃ r > R, Inverse c w z n r := by
  let a := 1-shell w R * account c z n
  have v : 0 < a := sub_pos.mpr e
  have k : 0 ≤ shell w R := by unfold shell; positivity
  let B := 1+shell w R/a
  have d : 0 < B := by unfold B; positivity
  have y : B ≤ shell w B := by
    have h : 1 ≤ B := le_add_of_nonneg_right (by positivity)
    exact le_mul_of_one_le_right d.le (h.trans (le_add_of_nonneg_left (norm_nonneg _)))
  obtain ⟨r,h,u⟩ := account_radius s t p d
  have o : 0 < r := h.choose_spec.1.pos
  refine ⟨r,?_,h⟩
  by_contra! l
  have b : shell w R * (shell w B)⁻¹ < a := by
    rw [← div_eq_mul_inv,div_lt_iff₀ (shell_pos w d),mul_comm a,← div_lt_iff₀ v]
    exact (lt_add_of_pos_left _ one_pos).trans_le y
  have j := mul_le_mul_of_nonneg_left u k
  have m := shell_mono w o.le l
  have q := mul_le_mul_of_nonneg_right m (inv_nonneg.mpr (shell_pos w o).le)
  rw [mul_inv_cancel₀ (shell_pos w o).ne'] at q
  unfold a at b
  linarith only [b,j,q]

public theorem account_inverse (s : Regular c n) (t : (quad c)^[n] z = w)
    (p : ∀ i < n, 0 < ‖(quad c)^[i] z‖) (r0 : 0 < R)
    (e : shell w R * account c z n < 1) :
    Inverse c w z n R := by
  obtain ⟨r,l,u⟩ := below_account s t p r0.le e
  have h := r0.trans l
  simpa only [mul_div_cancel₀ _ h.ne'] using u.shrink (div_pos r0 h) ((div_lt_one h).mpr l)

public theorem account_bound (s : Regular c n) (l : 0 < n)
    (p : ∀ i < n, 0 < ‖(quad c)^[i] z‖) :
    1 ≤ shell ((quad c)^[n] z) (4*‖z‖*‖mulAt c z n‖) * account c z n := by
  by_contra! e
  obtain ⟨_,u,h⟩ := below_account s rfl p (by positivity) e
  exact u.not_ge (h.slope l)

end
end MandelbrotArea.Periods.Backward
