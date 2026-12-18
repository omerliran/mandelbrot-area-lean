module

public import MandelbrotArea.BackwardMotion
public import MandelbrotArea.DiskZero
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
Prove existence and a derivative bound at a meeting of the moving
preimage and the diagonal. Only a local comparison on a circle
inside the disk of the motion is used.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}

namespace Tube
variable (h : Tube c r x v E 0 g)
include h

public lemma comparison (ht : t ∈ ball c r) :
    ‖(t-g t) - (1-v 0)*(t-c)‖ ≤ ‖c - x 0‖ + E 0 := by
  rw [show t-g t-(1-v 0)*(t-c) = c-x 0-(g t - x 0 - v 0 * (t-c)) by ring]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (h.error _ ht))

variable (p : 0 < R) (l : R < r) (e : ‖c-x 0‖ + E 0 < R * ‖1-v 0‖)
include p l e

public theorem meeting : ∃ a ∈ closedBall c R, g a = a := by
  have b : closedBall c R ⊆ ball c r := closedBall_subset_ball l
  obtain ⟨a,u,w⟩ := Return.local_zero_of_positive (F := fun t ↦ t-g t)
    (G := fun t ↦ (1-v 0)*(t-c)) p
    (fun t ht ↦ differentiableAt_id.sub (h.ana t (b ht)).differentiableAt)
    (fun _ _ ↦ by fun_prop) (mem_closedBall_self p.le) (by simp) (by
      intro t ht
      apply Return.quotient
      refine (h.comparison (b (sphere_subset_closedBall ht))).trans_lt ?_
      rw [norm_mul,← dist_eq_norm t c,mem_sphere.mp ht,mul_comm]
      exact e)
  exact ⟨a,u,(sub_eq_zero.mp w).symm⟩

omit p in
public theorem derivative (ha : a ∈ closedBall c R) (w : g a = a) :
    ‖1-deriv g a‖ * (r-R) ≤ 2*r*‖1-v 0‖ := by
  have b : ball a (r-R) ⊆ ball c r :=
    ball_subset_ball' (by linarith [mem_closedBall.mp ha])
  have u : MapsTo (fun t ↦ t-g t) (ball a (r-R))
      (closedBall (a-g a) (2*r*‖1-v 0‖)) := by
    intro t ht
    have d := b ht
    have m := norm_sub_norm_le (t-g t) ((1-v 0)*(t-c))
    rw [norm_mul,← dist_eq_norm t c] at m
    rw [mem_closedBall,w,sub_self,dist_zero_right]
    linarith [h.comparison d,mul_le_mul_of_nonneg_right l.le (norm_nonneg (1-v 0)),
      mul_le_mul_of_nonneg_right (mem_ball.mp d).le (norm_nonneg (1-v 0))]
  have k := sub_pos.mpr l
  have j := (le_div_iff₀ k).mp (Complex.norm_deriv_le_div_of_mapsTo_ball
    (analyticOnNhd_id.fun_sub (h.ana.mono b)).differentiableOn u k)
  rwa [((hasDerivAt_id' a).fun_sub (h.ana a (b (mem_ball_self k))).differentiableAt.hasDerivAt).deriv]
    at j

end Tube

end Backward

end
end MandelbrotArea.Rigidity
