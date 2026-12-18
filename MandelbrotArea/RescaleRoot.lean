module

public import MandelbrotArea.RescaleActual
public import MandelbrotArea.FullPullWidths
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A preimage with a large gap to its whole intermediate orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Branch
variable (h : Branch c n q B d)
include h

public lemma early_free (l : i < q) (p : x ∈ ball c (B*d)) : (quad c)^[i] x ≠ 0 := by
  intro e
  have k := h.univalent.deriv_ne_zero isOpen_ball p (iterate_entire c q x (mem_univ _))
  apply k
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm,iterate_add]
  have t := (quad_deriv c ((quad c)^[i] x)).comp x
    (iterate_entire c i x (mem_univ x)).differentiableAt.hasDerivAt
  rw [e,mul_zero,zero_mul] at t
  have g : HasDerivAt ((quad c)^[i+1]) 0 x := by rw [iterate_succ']; exact t
  rw [((iterate_entire c p _ (mem_univ _)).differentiableAt.hasDerivAt.comp x g).deriv,mul_zero]

public theorem central :
    ∃ z, (quad c)^[q+1] z = 0 ∧ B*‖z‖^2 < d ∧
      ∀ i, 0 < i → i ≤ q → B*d ≤ ‖(quad c)^[i] z‖^2 := by
  obtain ⟨y,p,t⟩ := h.zero
  obtain ⟨z,v⟩ := IsAlgClosed.exists_pow_nat_eq (y-c) (by decide : 0 < (2:ℕ))
  have a : (quad c)^[q+1] z = 0 := by rw [iterate_succ_apply,quad,v,sub_add_cancel,p]
  refine ⟨z,a,by rw [← norm_pow,v,← dist_eq_norm]; exact t,?_⟩
  intro i m b
  by_contra! g
  have u : (quad c)^[i+1] z ∈ ball c (B*d) := by
    rw [iterate_succ_apply',quad,mem_ball,dist_eq_norm,add_sub_cancel_right,norm_pow]; exact g
  exact h.early_free (show q-i < q by omega) u (by
    rw [← iterate_add_apply,show q-i+(i+1) = q+1 by omega,a])

public lemma radius_bound (a : (quad c)^[q+1] z = 0) (t : B*‖z‖^2 < d) :
    ‖z‖^2*‖dyn c q‖ ≤ 4*‖critical q c‖ := by
  have x : dist (quad c z) c = ‖z‖^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have v : ‖z‖^2 < B*d := by
    linarith only [t,h.positive,mul_le_mul_of_nonneg_right h.large (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_right h.large h.positive.le]
  have u := h.univalent.mono (ball_subset_ball v.le)
  have y : ‖z‖^2 * ‖deriv ((quad c)^[q]) c‖ / 4 ≤ ‖(quad c)^[q] c‖ := by
    by_contra! f
    obtain ⟨w,m,p⟩ := koebe_quarter' ((iterate_entire c q).mono (subset_univ _))
      u (show (0:ℂ) ∈ ball ((quad c)^[q] c) _ by rwa [mem_ball,dist_zero_left])
    rw [iterate_succ_apply] at a
    have e := h.univalent (ball_subset_ball v.le m) (mem_ball.mpr (x.trans_lt v))
      (p.trans a.symm)
    exact (mem_ball.mp m).ne (e ▸ x)
  rw [(state c c q).2.deriv,← critical_eq] at y
  change ‖z‖^2*‖dyn c q‖/4 ≤ ‖critical q c‖ at y
  linarith

end Branch

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
