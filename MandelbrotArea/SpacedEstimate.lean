module

public import MandelbrotArea.LogSize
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
A gap estimate linear in the logarithm of inverse precritical
spacing. In particular the gap need no longer grow quadratically
with the period.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}
variable {f H Y : ℂ → ℂ} {j : ℕ}

open Complex (exp)

public lemma safe_hit (y : 0 < r) (u : 0 < m)
    (d : 1000000000000 * (m:ℝ) * dist c a ≤ r) : c ∈ ball a (safe r) := by
  have z : 1 ≤ (m:ℝ) := by exact_mod_cast u
  rw [mem_ball,safe]
  linarith [mul_le_mul_of_nonneg_right z (dist_nonneg (x := c) (y := a))]


namespace Pivot
variable (p : Pivot a r n g Y H)
include p

public theorem estimate (u : 0 < m) (v : (1/8:ℝ)^m ≤ ‖g a - Y a‖)
    (l : ∀ t ∈ ball a (safe r), ‖stretching g n t‖ ≤ 76032*8^m)
    (w : 1000000000000 * (m:ℝ) * dist c a ≤ r) :
    dist c a * ‖centerDerivative a n‖ ≤ 8*max 1 (phaseValue c n (g c)) := by
  have y := safe_pos p.pos
  have hc := safe_hit p.pos u w
  have d : ‖logTransport a r n g Y H a‖ = safe r * ‖centerDerivative a n‖/2 := by
    rw [p.value,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos y,
      show ‖(2:ℂ)‖ = 2 by simp]
  rcases lt_or_ge ‖logTransport a r n g Y H a‖ 1 with e|e
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 8))
    linarith [mul_le_mul_of_nonneg_right (mem_ball.mp hc).le (norm_nonneg (centerDerivative a n))]
  have j := variation (show 0 < 48*m by omega) y (by norm_num : (0:ℝ) < 2) one_pos
    p.regular_log p.nonzero (fun t ht ↦ p.bound_log u v ht (l _ ht))
    (by simpa using e) hc (by
      rw [safe]; push_cast
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (dist_nonneg (x := c) (y := a))])
  have b := norm_sub_norm_le (logTransport a r n g Y H a) (logTransport a r n g Y H c)
  rw [norm_sub_rev] at b
  have q : ‖logTransport a r n g Y H a‖ ≤ 2*‖logTransport a r n g Y H c‖ := by linarith
  have i : ‖H c‖ ≤ 1/2 := by
    have k := sub_smul_dslope H a c
    rw [p.zero,sub_zero,smul_eq_mul] at k
    apply le_of_mul_le_mul_right _ y
    rw [← k,norm_mul,← dist_eq_norm]
    have f := mul_le_mul_of_nonneg_left (p.H_slope u v hc) (dist_nonneg (x := c) (y := a))
    unfold safe at f ⊢
    linarith [p.pos]
  have f := p.phase_cost (safe_sub p.pos hc) i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 8))
  apply le_of_mul_le_mul_left _ y
  have k := mul_le_mul_of_nonneg_left q (dist_nonneg (x := c) (y := a))
  rw [d] at k
  linarith

end Pivot

public theorem Anchor.spaced_estimate (h : Anchor a r n g) (b : 0 < n) (u : 0 < m)
    (s : Spacing c n (g c) ((1/4:ℝ)^m))
    (w : 1000000000000 * (m:ℝ) * dist c a ≤ r) :
    dist c a * ‖centerDerivative a n‖ ≤ 8*max 1 (phaseValue c n (g c)) := by
  obtain ⟨Y,H,p⟩ := h.pivot b
  have k (t) (ht : t ∈ ball a (safe r)) : 384*dist t a ≤ r := by
    have l : dist t a < r/100000000 := mem_ball.mp ht
    linarith [h.pos]
  have z {t} := h.spacing (t := t) u s (k _ (safe_hit h.pos u w))
  refine p.estimate u ?_ (fun t ht ↦ h.spaced_stretch (z (k _ ht)) (safe_sub h.pos ht)) w
  have x := mem_ball_self (x := a) h.pos
  obtain ⟨j,e,d⟩ := p.early
  rw [norm_sub_rev]
  exact z (k a (mem_ball_self (safe_pos h.pos))) j e.le _ (d.ends _ x)
    (sub_ne_zero.mp (p.left x)).symm

end
end MandelbrotArea.Rigidity
