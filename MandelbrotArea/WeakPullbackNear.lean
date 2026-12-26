module

public import MandelbrotArea.WeakPullbackBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An estimate uniform over all lengths of periodic orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Parapuzzle.Rim
noncomputable section
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep

variable {f g : ℂ → ℂ} {x y z c w : ℂ} {h : ℂ ≃ₜ ℂ}
  {U V : Set ℂ} {m n N : ℕ} {C η ε : ℝ}

/-- Finite iterates of the equation between the two dynamical planes
agree on some open neighborhood, even at a boundary point. -/
public theorem Chart.iterate_near (a : Chart ((quad c)^[n]) (filled ((quad c)^[n]) U) w h)
    (i : x ∈ filled ((quad c)^[n]) U) (m : ℕ) :
    h ∘ (quad c)^[n*m] =ᶠ[𝓝 x] (quad w)^[m] ∘ h := by
  obtain ⟨D,o,l,j⟩ := a.near
  induction m with
  | zero => simp
  | succ m ih =>
    have u : (quad c)^[n*m] x ∈ filled ((quad c)^[n]) U := by
      rw [iterate_mul]
      intro b
      rw [← iterate_add_apply]
      exact i _
    have v := (state c x (n*m)).2.continuousAt
    filter_upwards [v.eventually (o.eventually_mem (l u)),ih] with y s e
    change h ((quad c)^[n*m] y) = (quad w)^[m] (h y) at e
    rw [comp_apply,comp_apply,Nat.mul_succ,Nat.add_comm,iterate_add_apply,
      j _ s,e,iterate_succ_apply']

/-- A common bound for the physical multipliers, independent of
the length m, whenever the straightened multiplier is less than two. -/
public theorem Chart.bound_pull (a : Chart ((quad c)^[n]) (filled ((quad c)^[n]) U) w h) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃x m⦄, x ∈ filled ((quad c)^[n]) U →
      (quad w)^[m] (h x) = h x → ‖mulAt w (h x) m‖ < 2 → ‖mulAt c x (n*m)‖ ≤ C := by
  obtain ⟨C,v,s⟩ := a.principal.1.symm.scaled (B := 2) (by norm_num)
  refine ⟨C,v,?_⟩
  intro x m i j l
  have t : (quad c)^[n*m] x = x := h.injective ((a.iterate i m).trans j)
  exact pull_slope s (a.iterate_near i m) (state c x (n*m)).2 (state w (h x) m).2 l t

end
end MandelbrotArea.Periods.Parapuzzle.Rim
