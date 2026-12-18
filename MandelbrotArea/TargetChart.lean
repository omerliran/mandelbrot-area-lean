module

public import MandelbrotArea.InfiniteReturns
public import MandelbrotArea.ReverseGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The inclusion of the two disks in chart coordinates

In source coordinates choose the largest modulus attained on the
filled set. Its image under the return is again in the filled set,
so the inclusion map sends a point of at most this modulus to its square.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public lemma DiskMap.inverse {φ : ℂ → ℂ} {U : Set ℂ} (h : DiskMap φ U) :
    AnalyticOnNhd ℂ (invFunOn φ disk) U := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := h.bij.surjOn hx
  exact inverse_analytic isOpen_ball h.bij.injOn hz (h.analytic z hz)

@[expose] public def inclusion (φ ψ : ℂ → ℂ) := invFunOn ψ disk ∘ φ

namespace Charts

variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ}
    (h : Charts c n U V φ ψ) (s : U ⊆ V)

include h in
public theorem extreme (p : 0 ∈ filled ((quad c)^[n+1]) U)
    (k : IsCompact (filled ((quad c)^[n+1]) U)) :
    ∃ z ∈ disk, φ z ∈ filled ((quad c)^[n+1]) U ∧
      ∀ w ∈ disk, φ w ∈ filled ((quad c)^[n+1]) U → ‖w‖ ≤ ‖z‖ := by
  let L := invFunOn φ disk
  have b : ContinuousOn (fun x ↦ ‖L x‖) (filled ((quad c)^[n+1]) U) :=
    h.source.inverse.continuousOn.norm.mono (fun _ h ↦ h 0)
  obtain ⟨x,hx,t⟩ := k.exists_isMaxOn ⟨0,p⟩ b
  obtain ⟨z,l,rfl⟩ := h.source.bij.surjOn (show x ∈ U from hx 0)
  refine ⟨z,l,hx,fun w hw wh ↦ ?_⟩
  have m : ‖L (φ w)‖ ≤ ‖L (φ z)‖ := t wh
  rwa [show L (φ w) = w from h.source.bij.invOn_invFunOn.1 hw,
    show L (φ z) = z from h.source.bij.invOn_invFunOn.1 l] at m

include h s

public lemma inclusion_maps : MapsTo (inclusion φ ψ) disk disk :=
  fun _ hw ↦ (invFunOn_pos (h.target.bij.surjOn (s (h.source.bij.mapsTo hw)))).1

public lemma inclusion_comp {w : ℂ} (hw : w ∈ disk) :
    ψ (inclusion φ ψ w) = φ w :=
  h.target.bij.invOn_invFunOn.2 (s (h.source.bij.mapsTo hw))

public lemma inclusion_analytic : AnalyticOnNhd ℂ (inclusion φ ψ) disk :=
  fun w hw ↦ (h.target.inverse _ (s (h.source.bij.mapsTo hw))).comp (h.source.analytic w hw)

public lemma inclusion_inj : InjOn (inclusion φ ψ) disk := by
  intro x hx y hy e
  exact h.source.bij.injOn hx hy (by rw [← h.inclusion_comp s hx,← h.inclusion_comp s hy,e])

public lemma inclusion_deriv :
    deriv φ 0 = deriv ψ (inclusion φ ψ 0)*deriv (inclusion φ ψ) 0 := by
  have e : φ =ᶠ[𝓝 0] ψ ∘ inclusion φ ψ := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw
    exact (h.inclusion_comp s hw).symm
  exact e.deriv_eq.trans (deriv_comp _ (h.target.analytic _ (h.inclusion_maps s center_mem)).differentiableAt
    (h.inclusion_analytic s _ center_mem).differentiableAt)

public lemma edge {z : ℂ} (l : z ∈ disk) (p : φ z ∈ filled ((quad c)^[n+1]) U)
    (k : ∀ w ∈ disk, φ w ∈ filled ((quad c)^[n+1]) U → ‖w‖ ≤ ‖z‖)
    (t : 1+‖inclusion φ ψ 0‖ ≤ 2*‖z‖^2) :
    (1-‖inclusion φ ψ 0‖)^3 ≤ 16*‖deriv (inclusion φ ψ) 0‖ := by
  have m : (quad c)^[n+1] (φ z) ∈ filled ((quad c)^[n+1]) U := by
    intro j
    rw [← iterate_succ_apply]
    exact p _
  obtain ⟨w,hw,e⟩ := h.source.bij.surjOn (show (quad c)^[n+1] (φ z) ∈ U from m 0)
  have u : z^2 ∈ disk := by
    rw [disk,mem_ball_zero_iff,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp l) (by decide)
  have a : inclusion φ ψ w = z^2 := h.target.bij.injOn (h.inclusion_maps s hw) u
    ((h.inclusion_comp s hw).trans (e.trans (h.equation z l)))
  exact Univalent.edge (h.inclusion_analytic s) (h.inclusion_inj s) (h.inclusion_maps s)
    (k w hw (e.symm ▸ m)) (mem_ball_zero_iff.mp l) (by rw [a,norm_pow]) t

end Charts

end
end MandelbrotArea.Periods.Renorm
