module

public import MandelbrotArea.DiskLift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Moving the origin of a disk and measuring a branched pullback

Rebasing the charts at a common fixed point gives an exact ratio
of conformal radii. The critical coordinate is the preimage of the
fixed point in the source chart.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

public lemma rebase (d : DiskMap g V) (h : z ∈ disk) :
    ∃ f, DiskMap f V ∧ f 0 = g z ∧ ‖deriv f 0‖ = (1-‖z‖^2)*‖deriv g z‖ := by
  have l := mem_ball_zero_iff.mp h
  have a : AnalyticOnNhd ℂ (mobius z) disk :=
    fun w hw ↦ (contDiffAt_mobius (n := ⊤) l (mem_ball_zero_iff.mp hw)).analyticAt
  have b : AnalyticOnNhd ℂ (g ∘ mobius z) disk := fun w hw ↦
    (d.analytic _ (mapsTo_mobius l hw)).comp (a _ hw)
  refine ⟨_,DiskMap.of_bij b (d.bij.comp (bijOn_mobius l)),by simp,?_⟩
  rw [deriv_comp _ (d.analytic _ (mapsTo_mobius l Charts.center_mem)).differentiableAt
    (a _ Charts.center_mem).differentiableAt,deriv_mobius_zero l,mobius_zero,
    norm_mul,mul_comm,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonpos (by nlinarith [norm_nonneg z]),neg_sub]

public lemma rebase_radius (d : DiskMap f V) (a : DiskMap g V)
    (h : z ∈ disk) (eq : f 0 = g z) :
    ‖deriv f 0‖ = (1-‖z‖^2)*‖deriv g z‖ := by
  obtain ⟨k,m,e,t⟩ := rebase a h
  have l := eq.trans e.symm
  exact (le_antisymm (radius_mono d m Subset.rfl l)
    (radius_mono m d Subset.rfl l.symm)).trans t

public structure Pull (c p : ℂ) (n : ℕ) (U V : Set ℂ) (φ ψ : ℂ → ℂ) (w : ℂ) : Prop
    extends Charts c n U V φ ψ where
  nested : V ⊆ U
  inside : w ∈ disk
  src : φ w = p
  dst : ψ (w^2) = p

namespace Pull
variable {φ ψ : ℂ → ℂ} (h : Pull c p n U V φ ψ w)
include h

public lemma tangent : mulAt c p (n+1) * deriv φ w = deriv ψ (w^2) * (2*w) := by
  have l : (quad c)^[n+1] ∘ φ =ᶠ[𝓝 w] ψ ∘ (fun x : ℂ ↦ x^2) := by
    filter_upwards [isOpen_ball.eventually_mem h.inside] with x hx
    exact h.equation _ hx
  have t := l.deriv_eq
  rw [deriv_comp _ (state _ _ _).2.differentiableAt
    (h.source.analytic _ h.inside).differentiableAt,
    deriv_comp (h₂ := ψ) (h := fun x : ℂ ↦ x^2) w (h.target.analytic _ (disk_square h.inside)).differentiableAt
    (hasDerivAt_pow 2 w).differentiableAt,h.src,(state c p _).2.deriv,
    (hasDerivAt_pow 2 w).deriv] at t
  simpa [mulAt] using t

public lemma radius (a : DiskMap f U) (b : DiskMap g V) (s : f 0 = p) (t : g 0 = p) :
    ‖mulAt c p (n+1)‖*‖deriv f 0‖*(1+‖w‖^2) = 2*‖w‖*‖deriv g 0‖ := by
  rw [rebase_radius a h.source h.inside (s.trans h.src.symm),
    rebase_radius b h.target (disk_square h.inside) (t.trans h.dst.symm),norm_pow]
  have y := congrArg norm h.tangent
  rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at y
  linear_combination (1-‖w‖^4)*y

end Pull

end
end MandelbrotArea.Periods.ReturnJet
