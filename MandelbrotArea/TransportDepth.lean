module

public import MandelbrotArea.TransportTest
public import MandelbrotArea.DeepCoverage
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounding the derivative at a return of small relative depth
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

namespace Translation

variable {T S : ℝ}

variable {U V : Set ℂ} {φ ψ : ℂ → ℂ}

public lemma chain_of_charts (h : Charts a n U V φ ψ) :
    Chain a n (tailChart a n U ψ) := by
  refine ⟨⟨h.tail_analytic,h.tail_inj⟩,h.tail_zero,?_⟩
  intro x p y q e
  exact h.target.bij.injOn p q ((h.tail_equation p).symm.trans
    (e.trans (h.tail_equation q)))

public lemma PrefixTest.small (h : PrefixTest a n R) :
    640*‖critical n a‖ ≤ R := by
  have k : ‖signedSum a n‖ ≤ weights a n := partialSum_le le_rfl
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr h.1))).mp
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 640*‖critical n a‖)).trans h.2
  rw [sq]
  exact (mul_le_mul_of_nonneg_right k (norm_nonneg _)).trans (lower_cost _ _ _)

namespace Target

variable (h : Charts a n U V φ ψ) (s : U ⊆ V) (l : 640*‖critical n a‖ ≤ ‖deriv ψ 0‖)
include h s l

public lemma middle : ‖inclusion φ ψ 0‖ ≤ 1/160 := by
  have t := Univalent.lower h.target.analytic h.target.bij.injOn
    (mem_ball_zero_iff.mp (h.inclusion_maps s Charts.center_mem))
  rw [h.value,h.inclusion_center s,zero_sub,norm_neg] at t
  apply (mul_le_mul_iff_left₀ h.target_pos).mp
  linarith

public lemma outer (b : (1-‖inclusion φ ψ 0‖)^3 ≤ 16*‖deriv (inclusion φ ψ) 0‖) :
    ‖dyn a (n+1)‖ ≤ 13 := by
  have t := middle h s l
  have d := h.target_pos
  have v := (Univalent.recentered h.target.analytic h.target.bij.injOn
    (mem_ball_zero_iff.mp (h.inclusion_maps s Charts.center_mem))).2
  have x : ‖deriv ψ 0‖ ≤ 2 * ‖deriv ψ (inclusion φ ψ 0)‖ := by
    have p := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖inclusion φ ψ 0‖)
      (show 1+‖inclusion φ ψ 0‖ ≤ 161/160 by linarith) 3
    linarith [mul_le_mul_of_nonneg_left p (norm_nonneg (deriv ψ (inclusion φ ψ 0))),
      mul_le_mul_of_nonneg_right t d.le]
  have q : 1 ≤ 32*‖deriv (inclusion φ ψ) 0‖ := by
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 159/160)
      (show 159/160 ≤ 1-‖inclusion φ ψ 0‖ by linarith) 3
    linarith
  have e : ‖deriv ψ 0‖ ≤ 64 * ‖deriv φ 0‖ := by
    rw [h.inclusion_deriv s,norm_mul]
    linarith [mul_le_mul_of_nonneg_left q (norm_nonneg (deriv ψ (inclusion φ ψ 0)))]
  have m : ‖dyn a n‖*‖deriv ψ 0‖ ≤ 64^2 := by
    have k := pow_le_pow_left₀ d.le e 2
    have w := congrArg norm h.derivative
    rw [norm_mul,norm_pow] at w
    apply (mul_le_mul_iff_left₀ d).mp
    linarith [mul_le_mul_of_nonneg_left k (norm_nonneg (dyn a n))]
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  linarith [mul_le_mul_of_nonneg_left l (norm_nonneg (dyn a n))]

public theorem bounded (p : 0 ∈ filled ((quad a)^[n+1]) U)
    (k : IsCompact (filled ((quad a)^[n+1]) U)) : ‖dyn a (n+1)‖ ≤ 65 := by
  obtain ⟨z,v,hz,m⟩ := h.extreme p k
  rcases le_total (1+‖inclusion φ ψ 0‖) (2*‖z‖^2) with e|e
  · exact (outer h s l (h.edge s v hz m e)).trans (by norm_num)
  obtain ⟨x,hx,y,_,b⟩ := h.maximum p k
  have u : 159/320 ≤ 1-‖x‖^2 := by
    linarith [middle h s l,pow_le_pow_left₀ (norm_nonneg _) (m x hx y) 2]
  have t := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 159/320) u 2) (norm_nonneg (dyn a (n+1)))
  linarith

end Target

end Translation

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
