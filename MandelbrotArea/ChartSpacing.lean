module

public import MandelbrotArea.SpacedEstimate
public import MandelbrotArea.BranchCoverage
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
The univalent part of the quadratic-like chart gives a disk
around the distinguished precritical point. No other precritical
points through the same depth can lie in that disk.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm
variable {a c z x : ℂ} {n i m : ℕ} {U V : Set ℂ} {φ ψ g : ℂ → ℂ} {r d δ : ℝ}

public lemma precritical_zero (h : i < n) (v : (quad c)^[i] z = 0) :
    (orbit c z n).2 = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [orbit]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with e|e
    · subst i
      rw [(state c z n).1,v,mul_zero,zero_mul]
    · rw [ih e,mul_zero]

public lemma spacing_of_disk (b : IsOpen U) (p : InjOn ((quad c)^[n]) U)
    (k : x ∈ U) (e : (quad c)^[n] x = 0) (h : ball x d ⊆ U) : Spacing c n x d := by
  intro i l z v m
  by_contra! t
  have u : z ∈ U := h (mem_ball.mpr (by rwa [dist_eq_norm]))
  rcases l.eq_or_lt with l|l
  · subst i
    exact m (p u k (v.trans e.symm))
  · have j := p.deriv_ne_zero b u (iterate_entire c n z (mem_univ _))
    rw [(state c z n).2.deriv,precritical_zero l v] at j
    exact j rfl

public lemma Spacing.mono (k : Spacing c n x d) (b : r ≤ d) : Spacing c n x r :=
  fun _ u _ e l ↦ b.trans (k _ u _ e l)

namespace ChartsAt
variable (h : Charts c n U V φ ψ) (k : z ∈ disk)
include h k

omit k in
public lemma contains : ball (tailChart c n U ψ z)
    ((1-‖z‖) * ‖deriv (tailChart c n U ψ) z‖ / 4) ⊆ quad c '' U := by
  have d : ball z (1-‖z‖) ⊆ disk :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  apply (koebe_quarter' (h.tail_analytic.mono d) (h.tail_inj.mono d)).trans
  rintro _ ⟨w,hw,rfl⟩
  exact (invFunOn_pos (h.reaches (d hw))).1

public lemma large (e : ψ z = 0) :
    ‖critical n c‖ * (1-‖z‖)^2 ≤ ‖dyn c n‖ * ‖deriv (tailChart c n U ψ) 0‖ := by
  have v := mem_ball_zero_iff.mp k
  have l := Univalent.growth h.target.analytic h.target.bij.injOn v
  rw [e,h.value,zero_sub,norm_neg,le_div_iff₀ (by positivity),← h.tail_deriv,norm_mul] at l
  exact l.trans (mul_le_of_le_one_right (by positivity) v.le)

public lemma lower (e : ψ z = 0) (u : Level c (n+1) U V) :
    ‖critical n c‖^2 * (1-‖z‖)^12 / 131072 ≤
      (1-‖z‖) * ‖deriv (tailChart c n U ψ) z‖ / 4 := by
  have s : U ⊆ V := subset_closure.trans u.restriction.inside
  have v := mem_ball_zero_iff.mp k
  have l := (Univalent.reverse_growth h.tail_analytic h.tail_inj v).2
  have w := h.target_point s k e u.critical u.restriction.compact
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at w
  have b := large h k e
  have j := mul_le_mul_of_nonneg_left w (norm_nonneg (deriv (tailChart c n U ψ) 0))
  have f : ‖critical n c‖^2 * (1-‖z‖)^10 ≤
      4096*‖deriv (tailChart c n U ψ) 0‖ := by
    linarith [mul_le_mul_of_nonneg_left b
      (by positivity : 0 ≤ ‖critical n c‖ * (1-‖z‖)^8)]
  have o := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr v.le)
  linarith [mul_le_mul_of_nonneg_left f (sq_nonneg (1-‖z‖))]

end ChartsAt

public theorem spacing_level (u : Level c (n+1) U V) (h : Charts c n U V φ ψ)
    (p : x ∈ quad c '' U) (e : (quad c)^[n] x = 0) :
    Spacing c n x (‖critical n c‖^2 * (1-‖inclusion φ ψ 0‖)^12 / 131072) := by
  let z := inclusion φ ψ 0
  have s : U ⊆ V := subset_closure.trans u.restriction.inside
  have l : z ∈ disk := h.inclusion_maps s Charts.center_mem
  have t := h.inclusion_center s
  have y : tailChart c n U ψ z = x := by
    rw [tailChart,comp_apply,show ψ z = 0 from t,← e]
    exact h.tail_injective.leftInvOn_invFunOn p
  apply spacing_of_disk h.first_open h.tail_injective p e
  rw [← y]
  exact (ball_subset_ball (ChartsAt.lower h l t u)).trans (ChartsAt.contains h)

end
end MandelbrotArea.Rigidity
