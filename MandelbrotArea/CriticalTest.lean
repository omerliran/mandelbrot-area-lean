module

public import MandelbrotArea.CriticalReaction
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A fourth moment test for the existence of a center

No inverse chart occurs in the test, and the dependence on the
previous closest approach to zero is logarithmic.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n i j k l q : ℕ} {R r B δ L C A t : ℝ}
  {I J : Finset ℕ}

open Expansion Julia Envelope Recurrence Rigidity.Moving

namespace Inner
variable (d : Inner c n R δ)
include d

public theorem error (s : c ∈ M) (p : 0 < B) (h : clearance c n B)
    (b : signedSum c n ≠ 0) (e : critical n c ≠ 0) :
    (2*δ*R*Return.errorSum c (Return.radius c n) (Return.width c n) n)^2 ≤
      50 * ‖critical n c‖^2 * logWidth B * fourth c n := by
  let f i := share c n R δ i / ‖critical i c‖
  let g i := response c n i ^ 2
  let I := Finset.range n
  have x : ∑ i ∈ I, g i ^ 2 = fourth c n := by
    unfold g fourth I
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul]
  have v : (∑ i ∈ I, f i * g i)^2 ≤ 2 * logWidth B * fourth c n := by
    rw [← x]
    exact (Finset.sum_mul_sq_le_sq_mul_sq I f g).trans
      (mul_le_mul_of_nonneg_right (d.energy s p h)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have w : 2*δ*R*Return.errorSum c (Return.radius c n) (Return.width c n) n =
      5*‖critical n c‖ * ∑ i ∈ I, f i*g i := by
    rw [Return.errorSum,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i m ↦ step_identity d.toIsolated.nonzero b e
      (Finset.mem_range.mp m) R δ
  rw [w,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg (5*‖critical n c‖))]

public theorem pass (s : c ∈ M) (p : 0 < B) (h : clearance c n B)
    (b : signedSum c n ≠ 0) (e : critical n c ≠ 0)
    (v : 25 * ‖critical n c‖^2 * logWidth B * fourth c n < 2 * (δ*R)^2) :
    Return.Pass c n := by
  have l := d.positive
  have k := d.pos
  have u := d.toIsolated.nonzero
  have y := signedSum_regular u b
  have r := norm_pos_iff.mpr e
  have g := norm_pos_iff.mpr u
  refine ⟨by unfold Return.radius; positivity,by unfold Return.width; positivity,u,?_⟩
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*δ*R)).mp
  rw [mul_one]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [d.error s p h b e,v]

end Inner

public lemma deep (p : 0 < B) (h : clearance c n B) (e : 2*‖critical n c‖ ≤ B) :
    Inner c n (B/2) (1/16) := by
  refine ⟨⟨by positivity,?_⟩,by norm_num,by linarith⟩
  intro i l
  rw [dist_eq_norm]
  linarith [h i l,norm_sub_norm_le (critical i c) (critical n c)]

public theorem fourth_test (s : InfiniteReturns c) (p : 0 < B) (h : clearance c n B)
    (e : 2*‖critical n c‖ ≤ B) (b : signedSum c n ≠ 0)
    (v : 12800 * ‖critical n c‖^2 * logWidth B * fourth c n < B^2) :
    Return.Pass c n :=
  (deep p h e).pass s.exceptional_mem.1 p h b (s.no_center n) (by linarith only [v])

end
end MandelbrotArea.Periods.Renorm.Visits
