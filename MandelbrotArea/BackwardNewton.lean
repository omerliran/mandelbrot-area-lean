module

public import MandelbrotArea.BackwardVariation
public import MandelbrotArea.CompactContraction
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
The fixed-slope Newton map takes the parameter disk strictly
into itself. At its fixed point the derivative bound has no inverse
power of the margin in the comparison.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}

@[expose] public def newton (g : ℂ → ℂ) (u : ℂ) (t : ℂ) :=
  t - (t-g t)/u

namespace Tube
variable (h : Tube c r x v E 0 g)
include h

variable (p : 0 < r) (d : 0 ≤ E 0) (m : ‖c-x 0‖ + E 0 < r * ‖1-v 0‖)
include p d m

public theorem inward : ∃ R : ℝ, 0 < R ∧ R < r ∧ ‖c-x 0‖ + E 0 < R*‖1-v 0‖ ∧
    Renorm.Inside (ball c r) (closedBall c R) (newton g (1-v 0)) (r+‖c‖) := by
  have e := norm_nonneg (c-x 0)
  have y : 0 < ‖1-v 0‖ := pos_of_mul_pos_right (by linarith : 0 < r*‖1-v 0‖) p.le
  obtain ⟨R,u,w⟩ := exists_between ((div_lt_iff₀ y).mpr m)
  have t : 0 < R := lt_of_le_of_lt (by positivity) u
  have k := (div_lt_iff₀ y).mp u
  refine ⟨R,t,w,k,by positivity,?_,isOpen_ball,convex_closedBall _ _,isCompact_closedBall _ _,
    closedBall_subset_ball w,?_,?_⟩
  · exact ball_subset_ball' (by rw [dist_zero_right])
  · exact differentiableOn_id.sub
      ((differentiableOn_id.sub h.ana.differentiableOn).div_const _)
  · intro a ha
    rw [mem_closedBall,dist_eq_norm,
      show newton g (1-v 0) a - c =
        -((a-g a)-(1-v 0)*(a-c))/(1-v 0) by
        unfold newton
        have o := norm_pos_iff.mp y
        field_simp
        ring,
      norm_div,norm_neg,div_le_iff₀ y]
    exact (h.comparison ha).trans k.le

public theorem fixed : ∃ a ∈ ball c r, g a = a ∧
    ‖1 - deriv g a‖ ≤ 2*‖1-v 0‖ ∧ ∀ w ∈ ball c r, g w = w → w = a := by
  obtain ⟨R,b,e,l,q⟩ := h.inward p d m
  obtain ⟨a,ha,w⟩ := h.meeting b e l
  have u := q.sub ha
  have f (z) (j : g z = z) : newton g (1-v 0) z = z := by simp [newton,j]
  have s := q.attracts u (f _ w)
  have j := (hasDerivAt_id' a).fun_sub (((hasDerivAt_id' a).fun_sub
    (h.ana a u).differentiableAt.hasDerivAt).div_const (1-v 0))
  rw [show deriv (newton g (1-v 0)) a = _ from j.deriv] at s
  refine ⟨a,u,w,?_,?_⟩
  · have xx := norm_sub_norm_le ((1-deriv g a)/(1-v 0)) (1:ℂ)
    rw [norm_sub_rev,norm_one,norm_div] at xx
    have y : 0 < ‖1-v 0‖ := pos_of_mul_pos_right (by
      linarith [norm_nonneg (c-x 0)] : 0 < r*‖1-v 0‖) p.le
    exact (div_le_iff₀ y).mp (by linarith)
  · intro z hz zf
    have i : {z,a} ⊆ ball c r := insert_subset hz (singleton_subset_iff.mpr u)
    have o : SurjOn (newton g (1-v 0)) {z,a} {z,a} := by
      rintro t (rfl|e)
      · exact ⟨_,Or.inl rfl,f _ zf⟩
      · rw [mem_singleton_iff] at e
        exact ⟨_,Or.inr rfl,(f _ w).trans e.symm⟩
    exact q.subsingleton i o (Or.inl rfl) (Or.inr rfl)

end Tube

end Backward

end
end MandelbrotArea.Rigidity
