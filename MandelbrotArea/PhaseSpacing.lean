module

public import MandelbrotArea.TransportEstimate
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
Control the dynamical derivative by the separation from other
precritical points in one plane. The norm estimate is independent
of the number of iterates.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}

@[expose] public def Spacing (c : ℂ) (n : ℕ) (x : ℂ) (d : ℝ) :=
  ∀ i ≤ n, ∀ z : ℂ, (quad c)^[i] z = 0 → z ≠ x → d ≤ ‖z-x‖

public lemma phase_derivative (u : (quad c)^[n+1] x = 0)
    (v : (quad c)^[n] x ≠ 0) (b : 0 < d) (s : Spacing c (n+1) x d) :
    d * ‖(orbit c x (n+1)).2‖ ≤ 25344 * ‖c‖ := by
  let y := (quad c)^[n] x
  let F := fun z ↦ (quad c)^[n] z / (-y)
  have a : AnalyticOnNhd ℂ F (ball x d) := fun z _ ↦
    (Renorm.iterate_entire c n z (mem_univ _)).div_const
  have l (z) (hz : z ∈ ball x d) (i) (p : i ≤ n+1) (k : (quad c)^[i] z = 0) : z = x := by
    by_contra g
    exact (s i p z k g).not_gt (by rwa [← dist_eq_norm,← mem_ball])
  have h : y^2 + c = 0 := by
    rw [iterate_succ_apply',quad] at u
    exact u
  have q := schottky a b (by
    intro z hz
    refine div_ne_zero (fun w ↦ ?_) (neg_ne_zero.mpr v)
    exact v (l _ hz n (Nat.le_succ n) w ▸ w)) (by
    intro z hz e
    have w : (quad c)^[n] z = -y := (div_eq_one_iff_eq (neg_ne_zero.mpr v)).mp e
    have p := l _ hz (n+1) le_rfl (by rw [iterate_succ_apply',quad,w,neg_sq,h])
    rw [p] at w
    exact v (neg_eq_self.mp w.symm))
  have e : F x = -1 := by rw [show F x = y / -y by rfl,div_neg,div_self v]
  have j := ((state c x n).2.div_const (-y)).deriv
  rw [e,norm_neg,norm_one,Real.log_one,abs_zero,show deriv F x = _ from j,
    norm_div,norm_neg,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr v)] at q
  rw [orbit,(state c x n).1,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by simp]
  have k : ‖y‖^2 = ‖c‖ := by rw [← norm_pow,eq_neg_of_add_eq_zero_left h,norm_neg]
  change d * (2*‖y‖ * _) ≤ _
  rw [← k]
  linarith [mul_le_mul_of_nonneg_right q (norm_nonneg y)]

public lemma spacing_at_base (h : Anchor a r n g) (v : Spacing a n (g a) d)
    (l : 0 < i) (b : i ≤ n) : d ≤ ‖a - critical i a‖ := by
  have e := marks_apart h.free h.pull l b _ (mem_ball_self h.pos)
  have t := v _ (Nat.sub_le n i) _ ((marks h.pull b).ends _ (mem_ball_self h.pos)) e.symm
  rwa [meet h.base,h.base,norm_sub_rev] at t

end
end MandelbrotArea.Rigidity
