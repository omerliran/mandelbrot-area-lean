module

public import MandelbrotArea.StablePhase
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The radius of a stable disk at the return

If n ≥ 1 then the univalent tail cannot have zero in its domain.
Applying the quarter theorem to its inverse bounds the inradius of
the target and every disk of locally bounded dynamics at the return.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public theorem image_radius {H : ℂ → ℂ} {S : Set ℂ} {z b : ℂ} {R : ℝ}
    (a : AnalyticOnNhd ℂ H S) (i : InjOn H S) (o : IsOpen S)
    (hz : z ∈ S) (hb : b ∉ S) (p : 0 < R) (sub : ball (H z) R ⊆ H '' S) :
    R ≤ 4*dist b z*‖deriv H z‖ := by
  let g := invFunOn H S
  have m (w : ℂ) (hw : w ∈ ball (H z) R) : g w ∈ S ∧ H (g w) = w := invFunOn_pos (sub hw)
  have u : AnalyticOnNhd ℂ g (ball (H z) R) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := sub hw
    exact inverse_analytic o i hv (a v hv)
  have j : InjOn g (ball (H z) R) := by
    intro x hx y hy e
    exact (m x hx).2.symm.trans ((congrArg H e).trans (m y hy).2)
  have k := koebe_quarter' u j
  have f : g (H z) = z := i.leftInvOn_invFunOn hz
  have t : R*‖deriv g (H z)‖/4 ≤ dist b z := by
    by_contra! l
    rw [f] at k
    obtain ⟨w,hw,rfl⟩ := k (mem_ball.mpr l)
    exact hb (m w hw).1
  have e : H ∘ g =ᶠ[𝓝 (H z)] id := by
    filter_upwards [ball_mem_nhds _ p] with w hw
    exact (m w hw).2
  have b := e.deriv_eq
  rw [deriv_comp _ (by rw [f]; exact (a _ hz).differentiableAt)
    (u _ (mem_ball_self p)).differentiableAt,f,deriv_id'] at b
  have l := congrArg norm b
  rw [norm_mul,norm_one] at l
  linarith [mul_le_mul_of_nonneg_right t (norm_nonneg (deriv H z)),
    congrArg (fun x : ℝ ↦ x * R) l]

namespace Charts

variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)
include h

public lemma first_omits (b : 0 < n) : 0 ∉ quad c '' U := by
  intro e
  have t := h.tail_injective.deriv_ne_zero h.first_open e (iterate_entire c n _ (mem_univ _))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  exact t (return_derivatives c k).1

public theorem inradius {R : ℝ} (b : 0 < n) (p : 0 < R)
    (s : ball (critical n c) R ⊆ V) :
    R ≤ 4*‖c‖*‖dyn c n‖ := by
  have t : c ∈ quad c '' U :=
    ⟨φ 0,h.source.bij.mapsTo center_mem,by simp [quad,h.center]⟩
  have im : ball ((quad c)^[n] c) R ⊆ ((quad c)^[n]) '' (quad c '' U) := by
    rw [← critical_eq]
    intro y hy
    obtain ⟨w,hw,rfl⟩ := h.target.bij.surjOn (s hy)
    exact h.reaches hw
  have e := image_radius (fun z _ ↦ iterate_entire c n z (mem_univ _))
    h.tail_injective h.first_open t (h.first_omits b) p im
  rwa [dist_zero_left,(state c c n).2.deriv] at e

public theorem stable_radius {R : ℝ} (b : 0 < n) (p : 0 < R)
    (a : 0 ∈ filled ((quad c)^[n+1]) U) (k : IsCompact (filled ((quad c)^[n+1]) U))
    (v : U ⊆ V) (s : ∀ z ∈ ball (critical n c) R, StablePhase c z) :
    R ≤ 4*‖c‖*‖dyn c n‖ := by
  have m : critical n c ∈ filled ((quad c)^[n+1]) U := by
    rw [← zero_start]
    intro j
    rw [← iterate_succ_apply]
    exact a _
  apply h.inradius b p
  have d := stable_connected h.source_open k (convex_ball _ _).isPreconnected s
    ⟨_,mem_ball_self p,m⟩
  exact fun _ l ↦ v (d l 0)

end Charts

end
end MandelbrotArea.Periods.Renorm
