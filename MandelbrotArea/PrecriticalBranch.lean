module

public import MandelbrotArea.CentralVisit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Completing an inverse through the initial squaring step
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

public lemma extend_inverse (h : CentralInverse c i r ψ) (p : 0 < ρ) (q : ρ ≤ r)
    (b : ρ ≤ ‖critical i c‖) :
    ∃ φ, CentralInverse c (i+1) ρ φ ∧ quad c (φ 0) = ψ 0 := by
  have k := ball_subset_ball (x := (0:ℂ)) q
  have a : AnalyticOnNhd ℂ (fun z ↦ ψ z-c) (ball 0 ρ) :=
    fun z m ↦ (h.ana _ (k m)).sub analyticAt_const
  have d (z) (m : z ∈ ball (0:ℂ) ρ) : ψ z-c ≠ 0 := by
    intro e
    have t := h.inv _ (k m)
    rw [sub_eq_zero.mp e,← critical_eq] at t
    exact b.not_gt (t.symm ▸ mem_ball_zero_iff.mp m)
  obtain ⟨φ,u,_,v⟩ := a.exists_root d (n:=2) (by decide)
  have l (z) (m : z ∈ ball (0:ℂ) ρ) : quad c (φ z) = ψ z := by
    rw [quad,← v _ m,sub_add_cancel]
  exact ⟨φ,⟨p,u,fun z m ↦ by rw [iterate_succ_apply,l _ m,h.inv _ (k m)]⟩,l _ (mem_ball_self p)⟩

public lemma square_phase (i : ℕ) (m : quad c y = x) :
    ‖y‖^2 = ‖c-x‖ ∧ ‖mulAt c y (i+1)‖^2 = 4 * phaseValue c i x := by
  subst x
  have b : ‖c-quad c y‖ = ‖y‖^2 := by rw [norm_sub_rev,quad,add_sub_cancel_right,norm_pow]
  have d := (state c (quad c y) i).2.comp y (quad_deriv c y)
  have e : mulAt c y (i+1) = mulAt c (quad c y) i * (2*y) :=
    (state c y (i+1)).2.unique d
  refine ⟨b.symm,?_⟩
  rw [phaseValue,e,b,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  unfold mulAt
  ring

public lemma inverse_scale (h : CentralInverse c (i+1) r φ) :
    r ≤ 4 * ‖φ 0‖ * ‖mulAt c (φ 0) (i+1)‖ := by
  have k := mem_ball_self (x:=(0:ℂ)) h.pos
  have l := congrArg norm (h.derivative k)
  rw [norm_mul,norm_one] at l
  change ‖mulAt c (φ 0) (i+1)‖ * _ = 1 at l
  have u : r * ‖deriv φ 0‖ / 4 ≤ ‖φ 0‖ := by
    by_contra! a
    obtain ⟨z,m,e⟩ := koebe_quarter' h.ana h.inj
      (show (0:ℂ) ∈ ball (φ 0) _ by rwa [mem_ball,dist_zero_left])
    exact h.disjoint m (Nat.succ_pos i) e
  linarith only [mul_le_mul_of_nonneg_right u (norm_nonneg (mulAt c (φ 0) (i+1))),
    congrArg (r * ·) l]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
