module

public import MandelbrotArea.BackwardCenter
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
A derivative comparison in which the linear variations are
summed as complex numbers. The cost of the nonlinear terms is
explicit.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}

@[expose] public def correction (r : ℝ) (x v : ℕ → ℂ) (E : ℕ → ℝ) (i : ℕ) :=
  2 * (E i / ‖x i‖) + (size r v E i / ‖x i‖)^2

@[expose] public def indexCost (r : ℝ) (x v : ℕ → ℂ) (E : ℕ → ℝ) (d : ℂ) (i : ℕ) :=
  2 * (v i / x i * d).re + correction r x v E i

@[expose] public def cost (r : ℝ) (x v : ℕ → ℂ) (E : ℕ → ℝ) (n : ℕ) :=
  2 * ‖∑ i ∈ Finset.range n, v i/x i‖ * r +
    ∑ i ∈ Finset.range n, correction r x v E i

public lemma summed (x v : ℕ → ℂ) (E : ℕ → ℝ) (n : ℕ) (ht : t ∈ ball c r) :
    ∑ i ∈ Finset.range n, indexCost r x v E (t-c) i ≤ cost r x v E n := by
  unfold indexCost cost
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Complex.re_sum,← Finset.sum_mul]
  apply add_le_add_left
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) (by norm_num)
  rw [norm_mul,← dist_eq_norm t c]
  exact mul_le_mul_of_nonneg_left (mem_ball.mp ht).le (norm_nonneg _)

lemma scalar {u d : ℂ} {e k : ℝ} (p : 0 < ‖z‖) (h : ‖t-z-u*d‖ ≤ e)
    (b : ‖t-z‖ ≤ k) : ‖t‖^2 ≤
      Real.exp (2*(u/z*d).re + (2*(e/‖z‖) + (k/‖z‖)^2)) * ‖z‖^2 := by
  let w := (t-z)/z
  have x := norm_pos_iff.mp p
  have f : 1 + w = t/z := by unfold w; rw [sub_div,div_self x]; ring
  have l : w.re ≤ (u/z*d).re + e/‖z‖ := by
    have a : w-u/z*d = (t-z-u*d)/z := by unfold w; ring
    have j := Complex.re_le_norm (w-u/z*d)
    rw [Complex.sub_re,a,norm_div] at j
    linarith [div_le_div_of_nonneg_right h p.le]
  have m : ‖w‖^2 ≤ (k/‖z‖)^2 := pow_le_pow_left₀ (norm_nonneg _)
    (by rw [show w = _ from rfl,norm_div]; exact div_le_div_of_nonneg_right b p.le) 2
  rw [← div_le_iff₀ (by positivity),← div_pow,← norm_div,← f,Complex.sq_norm,
    Complex.normSq_add,Complex.normSq_one,← Complex.sq_norm,one_mul,Complex.conj_re]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith

namespace Plan
variable (h : Plan c r n x v E)
include h

variable (u : Motion c r n x v E g) (b : a ∈ ball c r) (w : g a = a)
include u b w

public lemma compare (l : i < n) :
    ‖critical i a‖^2 ≤ Real.exp (indexCost r x v E (a-c) i) * ‖x i‖^2 := by
  have d := u.follows _ b _ l
  have e := u.tracks _ b _ l
  rw [w,← critical_eq] at d e
  exact scalar (h.pos_x l) e d

public theorem product (l : i ≤ n) :
    ‖dyn a i‖^2 ≤ Real.exp (∑ j ∈ Finset.range i, indexCost r x v E (a-c) j) *
      ‖(orbit c (x 0) i).2‖^2 := by
  induction i with
  | zero => simp [orbit,dyn]
  | succ i ih =>
    have t := mul_le_mul (h.compare u b w l) (ih (Nat.le_of_succ_le l))
      (sq_nonneg _) (by positivity)
    rw [dyn_succ,orbit,(state _ _ _).1,h.orbit_eq (Nat.le_of_succ_le l),
      Finset.sum_range_succ,Real.exp_add,norm_mul,norm_mul,norm_mul,norm_mul]
    simp only [mul_pow]
    linarith [mul_le_mul_of_nonneg_left t (sq_nonneg ‖(2:ℂ)‖)]

public theorem distortion : ‖dyn a n‖^2 ≤
    Real.exp (cost r x v E n) * ‖(orbit c (x 0) n).2‖^2 :=
  (h.product u b w le_rfl).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (summed _ _ _ _ b)) (sq_nonneg _))

end Plan

end Backward

end
end MandelbrotArea.Rigidity
