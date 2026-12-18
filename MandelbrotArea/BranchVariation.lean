module

public import MandelbrotArea.LinearBridge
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
Relative variation on a zero-free parameter disk.
Take a large analytic root and apply Schwarz's lemma before
raising the result to the original power.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a t w : ℂ} {r B L : ℝ} {m : ℕ} {f : ℂ → ℂ}

lemma near_power (h : m * ‖w-1‖ ≤ 1/2) : ‖w^m - 1‖ ≤ 2*m * ‖w-1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at h ⊢
    have n := norm_nonneg (w-1)
    have u := ih (by linarith)
    have b : ‖w^m‖ ≤ 2 := by
      have e := norm_sub_norm_le (w^m) (1:ℂ)
      rw [norm_one] at e
      linarith
    rw [show w^(m+1)-1 = w^m*(w-1)+(w^m-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_right b n]

public theorem variation (p : 0 < m) (y : 0 < r) (b : 0 < B) (s : 0 < L)
    (h : AnalyticOnNhd ℂ f (ball a r)) (v : ∀ z ∈ ball a r, f z ≠ 0)
    (u : ∀ z ∈ ball a r, ‖f z‖ ≤ B^m) (q : (1/L)^m ≤ ‖f a‖)
    (ht : t ∈ ball a r) (d : 32 * m * B * L * dist t a ≤ r) :
    ‖f t - f a‖ ≤ ‖f a‖/8 := by
  obtain ⟨g,k,_,e⟩ := h.exists_root v p.ne'
  have c := mem_ball_self (x := a) y
  have w (z) (hz : z ∈ ball a r) : ‖g z‖ ≤ B := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) b.le p.ne',← norm_pow,← e z hz]
    exact u z hz
  have l : 1/L ≤ ‖g a‖ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) p.ne',← norm_pow,← e a c]
    exact q
  have x := lt_of_lt_of_le (by positivity : 0 < 1/L) l
  have m' : MapsTo g (ball a r) (closedBall (g a) (2*B)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [w z hz,w a c])
  have K := Complex.dist_le_div_mul_dist_of_mapsTo_ball k.differentiableOn m' ht
  let z := g t / g a
  have j : m * ‖z - 1‖ ≤ 1/16 := by
    have G : z - 1 = (g t - g a)/g a := by
      rw [sub_div,div_self (norm_pos_iff.mp x)]
    rw [G,norm_div,← dist_eq_norm,← mul_div_assoc,div_le_iff₀ x]
    refine (mul_le_mul_of_nonneg_left K (Nat.cast_nonneg _)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 1/16)))
    field_simp
    linarith
  have f1 : f t - f a = (z^m - 1)*f a := by
    rw [sub_mul,one_mul,e t ht,e a c,← mul_pow,show z*g a = g t from
      div_mul_cancel₀ _ (norm_pos_iff.mp x)]
  rw [f1,norm_mul]
  have q1 := near_power (w := z) (m := m) (by linarith)
  linarith [mul_le_mul_of_nonneg_right
    (show ‖z^m - 1‖ ≤ 1/8 by linarith) (norm_nonneg (f a))]

end
end MandelbrotArea.Rigidity
