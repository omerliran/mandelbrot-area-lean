module

public import MandelbrotArea.LogIsolation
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
import Mathlib.Tactic.LinearCombination

/-!
Carry the multiplier derivative using the logarithm of the ratio of
the displacements from the pivot. This transported quantity has no
zeros on the smaller disk.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}
variable {f H Y : ℂ → ℂ} {j : ℕ}

open Complex (exp)

@[expose] public def logTransport (a : ℂ) (r : ℝ) (n : ℕ) (g Y H : ℂ → ℂ) (t : ℂ) : ℂ :=
  safe r * stretching g n t ^ 2 * (g t - Y t) * dslope H a t

namespace Pivot
variable (p : Pivot a r n g Y H)
include p

public lemma deriv_at_base : (g a-Y a)*deriv H a = 1-deriv g a := by
  have x := mem_ball_self (x := a) p.pos
  have k := (p.analytic _ x).differentiableAt.hasDerivAt
  have h := (((p.pull.ana _ x).differentiableAt.hasDerivAt.fun_sub k).fun_mul
    (p.ana _ x).differentiableAt.hasDerivAt.cexp).congr_of_eventuallyEq
    (f₁ := fun t ↦ t-Y t) (by filter_upwards [ball_mem_nhds a p.pos] with z hz using (p.trace hz).symm)
  have l := h.unique ((hasDerivAt_id' a).fun_sub k)
  rw [p.zero,Complex.exp_zero] at l
  linear_combination l

public lemma value : logTransport a r n g Y H a = safe r * centerDerivative a n / 2 := by
  have h : Anchor a (safe r) n g := ⟨safe_pos p.pos,(show safe r ≤ r by
    unfold safe; linarith [p.pos]).trans p.small,fun z hz ↦ p.free _ (safe_sub p.pos hz),
    ⟨p.pull.ana.mono (safe_sub p.pos),fun z hz ↦ p.pull.ends _ (safe_sub p.pos hz)⟩,p.base⟩
  rw [← h.at_base,transport,logTransport,dslope_same,dslope_same,
    ((hasDerivAt_id' a).fun_sub (p.pull.ana a (mem_ball_self p.pos)).differentiableAt.hasDerivAt).deriv,
    mul_assoc _ (g a-Y a),p.deriv_at_base]

public lemma nonzero (t) (ht : t ∈ ball a (safe r)) : logTransport a r n g Y H t ≠ 0 := by
  by_cases k : t = a
  · rw [k,p.value]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (safe_pos p.pos).ne')
      (centerDerivative_ne p.closed p.first)) two_ne_zero
  have b := safe_sub p.pos ht
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (safe_pos p.pos).ne')
    (pow_ne_zero 2 ((p.regular le_rfl).2.1 _ b))) (p.left b)) ?_
  intro e
  have q := sub_smul_dslope H a t
  rw [p.zero,sub_zero,e,smul_zero] at q
  exact k (p.isolated ht q.symm).symm

public lemma regular_log : AnalyticOnNhd ℂ (logTransport a r n g Y H) (ball a (safe r)) := by
  intro t ht
  have b := safe_sub p.pos ht
  exact ((analyticAt_const.mul (((p.regular le_rfl).1 _ b).pow 2)).mul
    ((p.pull.ana _ b).sub (p.analytic _ b))).mul ((p.ana _ b).dslope)

public lemma phase_cost (hc : c ∈ ball a r) (w : ‖H c‖ ≤ 1/2) :
    dist c a * ‖logTransport a r n g Y H c‖ ≤ 2 * safe r * phaseValue c n (g c) := by
  have d := sub_smul_dslope H a c
  rw [smul_eq_mul,p.zero,sub_zero] at d
  have e : ‖H c‖ ≤ 2*‖exp (H c)-1‖ := by
    have q := norm_sub_norm_le (H c) (exp (H c)-1)
    rw [norm_sub_rev (H c)] at q
    nlinarith [Complex.norm_exp_sub_one_sub_id_le (show ‖H c‖ ≤ 1 by linarith),norm_nonneg (H c)]
  have u := mul_le_mul_of_nonneg_left e (norm_nonneg (g c - Y c))
  rw [mul_left_comm _ 2,← norm_mul _ (exp (H c) - 1),mul_sub,p.trace hc,mul_one,
    sub_sub_sub_cancel_right] at u
  rw [dist_eq_norm,← norm_mul,logTransport,mul_left_comm _ _ (dslope H a c),d,
    norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (safe_pos p.pos)]
  unfold phaseValue stretching
  linarith [mul_le_mul_of_nonneg_left u (by have := safe_pos p.pos; positivity :
    0 ≤ safe r * ‖(orbit c (g c) n).2‖^2)]

end Pivot

end
end MandelbrotArea.Rigidity
