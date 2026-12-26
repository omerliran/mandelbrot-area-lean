module

public import MandelbrotArea.WeakPullbackNear

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One threshold for arbitrarily many physical periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Parapuzzle.Rim
noncomputable section
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep

variable {f g : ℂ → ℂ} {x y z c w : ℂ} {h : ℂ ≃ₜ ℂ}
  {U V : Set ℂ} {m n N : ℕ} {C η ε : ℝ}

open Renorm.Visits.LocalCubic.Repel (iterate_multiplier)

/-- For each requested physical tolerance a single threshold on the
straightened multiplier works for every period. We even allow norm one
on the target side of the conjugacy. -/
public theorem Chart.pull_threshold (a : Chart ((quad c)^[n]) (filled ((quad c)^[n]) U) w h)
    (p₀ : 0 < n) (s : InfiniteReturns c) (v : w ∈ M) (b : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ⦃z m⦄, 0 < m → (quad w)^[m] z = z →
      ‖mulAt w z m‖ < 1 + ε → NearlyNeutral.Cycle c (h.symm z) (n*m) η := by
  obtain ⟨C,c₀,j⟩ := a.bound_pull
  obtain ⟨N,_,k⟩ := exists_nat_pow_near c₀ (show 1 < 1+η by linarith only [b])
  have so : IsOpen {t : ℝ | t^(N+1) < 2} :=
    isOpen_lt (continuous_id.pow _) continuous_const
  have k₀ : (1:ℝ) ∈ {t : ℝ | t^(N+1) < 2} := by simp
  obtain ⟨r,t,o⟩ := Metric.isOpen_iff.mp so 1 k₀
  have d : (1+r/2)^(N+1) < 2 := by
    apply o
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos t)]
    exact half_lt_self t
  refine ⟨r/2,half_pos t,?_⟩
  intro z m i q u
  have z₀ : h (h.symm z) = z := h.apply_symm_apply z
  have e : h.symm z ∈ filled ((quad c)^[n]) U := by
    rw [← a.member,z₀]
    exact periodic_body v i q
  have f : (quad c)^[n*m] (h.symm z) = h.symm z := by
    apply h.injective
    rw [a.iterate e m,z₀,q]
  have p : 0 < n*m := Nat.mul_pos p₀ i
  refine ⟨p,f,Envelope.all_repelling s p f,?_⟩
  have f₀ : (quad w)^[(N+1)*m] (h (h.symm z)) = h (h.symm z) := by
    rw [z₀,Nat.mul_comm,iterate_mul,iterate_fixed q]
  have l : ‖mulAt w (h (h.symm z)) ((N+1)*m)‖ < 2 := by
    rw [z₀,iterate_multiplier q,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) u.le _).trans_lt d
  have t₀ := j e f₀ l
  rw [mul_left_comm n (N+1) m,iterate_multiplier f,norm_pow] at t₀
  exact lt_of_pow_lt_pow_left₀ (N+1) (by positivity) (t₀.trans_lt k)

end
end MandelbrotArea.Periods.Parapuzzle.Rim
