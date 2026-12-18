module

public import MandelbrotArea.RescaleOrder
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
# Earlier critical orbit clearance forced by a rescaled transition
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

public lemma radius_floor (b : 0 < R) (s : c ∉ test (i+1))
    (d : InjOn ((quad c)^[i]) (ball c R))
    (f : ∀ z ∈ ball c R, (quad c)^[i] z ≠ 0) :
    R ≤ 128*‖critical i c‖^2 := by
  have t : 0 < ‖critical i c‖ := by
    rw [critical_eq]
    exact norm_pos_iff.mpr (f c (mem_ball_self b))
  by_contra! j
  apply s (disk_attracts (z:=0) (show 0 < 2*‖critical i c‖ by positivity)
    (show 2*‖critical i c‖ < 3*‖critical i c‖ by linarith only [t]) ?_)
  intro z u
  have v : quad c z ∈ ball c (R/8) := by
    rw [mem_ball,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp u).le 2
    nlinarith only [j,h,sq_nonneg ‖critical i c‖]
  rw [mem_closedBall_zero_iff,iterate_succ_apply,critical_eq]
  exact Contacts.Folds.smaller d ((iterate_entire _ _).mono (subset_univ _)) f v

public theorem Branch.earlier (h : Branch c n q B d) (s : NoShort c n) (t : i < q) :
    B*d ≤ 128*‖critical i c‖^2 := by
  have a : InjOn ((quad c)^[i]) (ball c (B*d)) := by
    intro x hx y hy e
    apply h.univalent hx hy
    rw [← Nat.sub_add_cancel t.le,iterate_add_apply,iterate_add_apply,e]
  apply radius_floor (by have := h.positive; have := h.large; positivity)
    (s (i+1) (t.trans h.short)) a
  intro x hx e
  have k := h.univalent.deriv_ne_zero isOpen_ball hx (iterate_entire c q x (mem_univ _))
  apply k
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [Nat.add_comm,iterate_add]
  have t' := (quad_deriv c ((quad c)^[i] x)).comp x
    (iterate_entire c i x (mem_univ x)).differentiableAt.hasDerivAt
  rw [e,mul_zero,zero_mul] at t'
  have g' : HasDerivAt ((quad c)^[i+1]) 0 x := by
    rw [iterate_succ']
    exact t'
  rw [((iterate_entire c p _ (mem_univ _)).differentiableAt.hasDerivAt.comp x g').deriv,mul_zero]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
