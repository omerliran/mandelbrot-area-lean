module

public import MandelbrotArea.TransportSlope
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
Apply the zero-free variation estimate to the transported
Jacobian. This controls the displacement in units of conformal radius
by the dynamical error in the original parameter's phase plane.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c : ℂ} {r : ℝ} {n i : ℕ} {g : ℂ → ℂ}

@[expose] public def innerRadius (r : ℝ) (n : ℕ) := r / (3072 * (n+1:ℝ))

@[expose] public def phaseValue (c : ℂ) (n : ℕ) (x : ℂ) :=
  ‖(orbit c x n).2‖^2 * ‖c - x‖

namespace Anchor
variable (h : Anchor a r n g)
include h

public lemma positive : 0 < innerRadius r n := by have := h.pos; unfold innerRadius; positivity

public lemma sub : ball a (innerRadius r n) ⊆ ball a r :=
  ball_subset_ball (div_le_self h.pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))

public lemma transport_ana : AnalyticOnNhd ℂ (transport a r n g) (ball a r) := by
  intro z hz
  exact (analyticAt_const.mul (((h.regular le_rfl).1 z hz).pow 2)).mul
    ((analyticAt_id.sub (h.pull.ana z hz)).dslope)

public lemma dslope_bound (t) (ht : t ∈ ball a r) :
    ‖dslope (fun z ↦ z-g z) a t‖ * r ≤ 6 := by
  let f := fun t ↦ t-g t
  have v : MapsTo f (ball a r) (closedBall (f a) 6) := by
    intro z hz
    have u : ‖g z‖ ≤ 3 := h.control (Nat.zero_le _) hz
    rw [mem_closedBall,dist_eq_norm,show f a = 0 from sub_eq_zero.mpr h.base.symm,sub_zero]
    exact (norm_sub_le z (g z)).trans (by linarith [h.param hz])
  have t0 := Complex.norm_dslope_le_div_of_mapsTo_ball
    (analyticOnNhd_id.fun_sub h.pull.ana).differentiableOn v ht
  rw [le_div_iff₀ h.pos] at t0
  exact t0

public lemma transport_bound (t) (ht : t ∈ ball a r) : ‖transport a r n g t‖ ≤ 36^(n+1) := by
  have t0 := h.dslope_bound t ht
  rw [transport,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos,
    norm_pow,mul_comm r,mul_assoc,mul_comm r,pow_succ]
  apply mul_le_mul _ (by linarith : ‖dslope (fun t ↦ t-g t) a t‖ * r ≤ 36)
    (mul_nonneg (norm_nonneg _) h.pos.le) (by positivity : 0 ≤ (36:ℝ)^n)
  refine (pow_le_pow_left₀ (norm_nonneg _) ((h.regular le_rfl).2.2 t ht) 2).trans_eq ?_
  rw [← pow_mul,mul_comm,pow_mul]
  rw [show (6:ℝ)^2 = 36 by norm_num]

public lemma transport_nonzero {t} (ht : t ∈ ball a r)
    (unique : g t = t → a = t) : transport a r n g t ≠ 0 := by
  by_cases e : t = a
  · rw [e,h.at_base]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h.pos.ne')
      (centerDerivative_ne h.closed h.first)) two_ne_zero
  intro d
  have l := h.at_other t
  rw [d,mul_zero] at l
  have z := (h.regular le_rfl).2.1 t ht
  have q := (mul_eq_zero.mp l.symm).resolve_left (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr h.pos.ne') (pow_ne_zero 2 z))
  exact e (unique (sub_eq_zero.mp q).symm).symm

public lemma transport_ne (t) (ht : t ∈ ball a (innerRadius r n)) :
    transport a r n g t ≠ 0 := by
  exact h.transport_nonzero (h.sub ht)
    (isolated_branch h.pos h.small h.free h.pull h.base ht)

public lemma hit (u : 4000000 * (n+1:ℝ)^2 * dist c a ≤ r) : c ∈ ball a (innerRadius r n) := by
  have p := h.pos
  rw [innerRadius,mem_ball,lt_div_iff₀ (by positivity)]
  have v : 1 ≤ (n+1:ℝ) := by simp
  have w : dist c a * (3072 * (n+1:ℝ)) ≤ 2000000 * (n+1:ℝ)^2 * dist c a := by
    rw [mul_comm (dist c a)]
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    nlinarith
  linarith

public theorem estimate_of (m : c ∈ ball a r)
    (hyp : 1 ≤ ‖transport a r n g a‖ →
      ‖transport a r n g c - transport a r n g a‖ ≤ ‖transport a r n g a‖/8) :
    dist c a * ‖centerDerivative a n‖ ≤ 4*max 1 (phaseValue c n (g c)) := by
  have y := h.pos
  have d : ‖transport a r n g a‖ = r * ‖centerDerivative a n‖/2 := by
    rw [h.at_base,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos y,
      show ‖(2:ℂ)‖ = 2 by simp]
  rcases lt_or_ge ‖transport a r n g a‖ 1 with e|e
  · have l := mem_ball.mp m
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 4))
    linarith [mul_le_mul_of_nonneg_right l.le (norm_nonneg (centerDerivative a n))]
  have v := hyp e
  have b := norm_sub_norm_le (transport a r n g a) (transport a r n g c)
  rw [norm_sub_rev] at b
  have w : ‖transport a r n g a‖ ≤ 2*‖transport a r n g c‖ := by linarith
  have j : dist c a * ‖transport a r n g c‖ = r * phaseValue c n (g c) := by
    rw [dist_eq_norm,← norm_mul,h.at_other,norm_mul,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos h.pos,mul_assoc]
    rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 4))
  apply le_of_mul_le_mul_left _ y
  have k := mul_le_mul_of_nonneg_left w (dist_nonneg (x := c) (y := a))
  rw [d] at k
  linarith

public theorem estimate (u : 4000000 * (n+1:ℝ)^2 * dist c a ≤ r) :
    dist c a * ‖centerDerivative a n‖ ≤ 4*max 1 (phaseValue c n (g c)) := by
  have m := h.hit u
  apply h.estimate_of (h.sub m)
  intro e
  exact variation (Nat.succ_pos n) h.positive (by norm_num : (0:ℝ) < 36) one_pos
    (h.transport_ana.mono h.sub) h.transport_ne (fun t ht ↦ h.transport_bound t (h.sub ht))
    (by simpa using e) m (by
      rw [innerRadius,le_div_iff₀ (by positivity)]
      push_cast
      linarith [mul_nonneg (sq_nonneg (n+1:ℝ)) (dist_nonneg (x := c) (y := a))])

end Anchor

end
end MandelbrotArea.Rigidity
