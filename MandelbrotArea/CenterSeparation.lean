module

public import MandelbrotArea.DynamicalCurvature
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separation at all algebraic centers

The conformal radius bound after the first critical step gives
a uniform lower distance to every competing preimage of zero.
In particular every early critical value is bounded away from
zero on the scale of the dynamical derivative.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

variable {i : ℕ}

public theorem separation (e : critical n a = 0) (v : ∀ j < n, critical j a ≠ 0)
    (b : i ≤ n) (t : (quad a)^[i] z = 0) (k : z ≠ a) :
    1 ≤ 4 * ‖dyn a n‖^2 * ‖z-a‖ := by
  by_contra! l
  obtain ⟨g,h,p⟩ := Free.radius e v l
  obtain ⟨f,o,j,d,y⟩ := h.lifted e
  have w : (quad a)^[n] ∘ f =ᶠ[𝓝 0] g := mem_of_superset (ball_mem_nhds _ one_pos) y
  have m := w.deriv_eq
  rw [deriv_comp _ (iterate_entire a n _ (mem_univ _)).differentiableAt
    (o _ Charts.center_mem).differentiableAt,d,(state _ _ _).2.deriv,← dyn] at m
  rw [← m,norm_mul,← mul_assoc,← sq,mul_comm 4,mul_assoc] at p
  have r := (mul_lt_mul_iff_right₀ (sq_pos_of_pos (norm_pos_iff.mpr (dyn_before_return v)))).mp p
  have x : z ∈ ball (f 0) (1*‖deriv f 0‖/4) := by rw [mem_ball,d,dist_eq_norm]; linarith
  obtain ⟨u,hu,rfl⟩ := koebe_quarter' o j x
  have q := y _ hu
  rcases b.eq_or_lt with l|l
  · subst i
    rw [t] at q
    exact k ((congrArg f (h.inj hu Charts.center_mem (q.symm.trans h.origin.symm))).trans d)
  · rw [show n = n-(i+1)+1+i by omega,iterate_add_apply,t,zero_start] at q
    exact h.avoids (n-(i+1)) (by omega) ⟨u,hu,q.symm⟩

public theorem early (e : critical n a = 0) (v : ∀ j < n, critical j a ≠ 0) (b : i < n) :
    1 ≤ 2 * ‖dyn a n‖ * ‖critical i a‖ := by
  have t : (quad a)^[n-(i+1)] (quad a (critical i a)) = 0 := by
    rw [critical_eq,← iterate_succ_apply' (quad a) i,← iterate_add_apply,Nat.sub_add_cancel b,
      ← critical_eq,e]
  have k : quad a (critical i a) ≠ a := by simp [quad,v i b]
  have l := separation e v (Nat.sub_le _ _) t k
  rw [quad,add_sub_cancel_right,norm_pow] at l
  by_contra! x
  have h := pow_lt_one₀ (by positivity) x (by decide : 2 ≠ 0)
  linarith

end
end MandelbrotArea.Periods.ReturnJet
