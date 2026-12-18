module

public import MandelbrotArea.PushRingNodes
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A lower bound on the finite transfer error from a single expanding time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

public lemma recovery {v : ℕ → ℂ} (h : Frame c k r v)
    (u : clearance c n B) (p : 0 < B) (l : 0 < n) (y : 0 < k)
    (t : 6*(k:ℝ)^3*r ≤ B^2) (b : 2 * weights c n ≤ (2:ℝ)^k) :
    1/2 ≤ ‖∑ i ∈ indices k, coeff (indices k) v c i * ((v i-c)*transform c n (v i))‖ := by
  have a : ∀ i ∈ indices k, 0 < dist (v i) c ∧ 3*dist (v i) c ≤ B^2 := by
    intro i q
    have e : 0 < (i:ℝ) := zero_lt_one.trans_le (ip q)
    have g := h.pos
    exact ⟨(by positivity : 0 < (i:ℝ)^3*r).trans_le (h.lower i q),
      by linarith only [h.upper i q,mul_le_mul_of_nonneg_right (cube_le q) g.le,t]⟩
  have z : 0 ∉ indices k := by simp [indices]
  have d := remainder u p l h.injective z ⟨1,mem.mpr ⟨le_rfl,y⟩⟩ a
  have e : weights c n * (1/2:ℝ)^(indices k).card ≤ 1/2 := by
    rw [show (indices k).card = k by simp [indices],div_pow,one_pow,← mul_div_assoc,
      mul_one,div_le_iff₀ (by positivity)]
    linarith only [b]
  have f := d.trans e
  generalize (∑ i ∈ indices k, coeff (indices k) v c i * ((v i-c)*transform c n (v i))) = X at *
  have j := norm_sub_norm_le (1:ℂ) X
  rw [norm_one,norm_sub_rev] at j
  linarith only [j,f]

public theorem estimate_local (s : InfiniteReturns c) (l : 0 < n) (q : 0 < m)
    (u : clearance c n B) (p : 0 < B) (a : 0 < r)
    (d : 6 ≤ ‖dyn c m‖ * r) (y : 0 < k)
    (t : 8*(k:ℝ)^3*r ≤ B^2) (b : 2 * weights c n ≤ (2:ℝ)^k)
    (yA : 0 < A) (aA : (∫ z in ball c (2*(k:ℝ)^3*r) ∩ gone c m, ‖transform c n z‖) ≤ 8*π*A) :
    r ≤ 2^27*k*(m:ℝ)*A := by
  have z := (u 0 l).trans (critical_bound s.exceptional_mem.1 0)
  have w : 2*(k:ℝ)^3*r ≤ 1 := by nlinarith only [t,pow_le_pow_left₀ p.le z 2]
  obtain ⟨v,h,j⟩ := nodes_local s q a d w n yA aA
  have e := (recovery h u p l y
    (by linarith only [t,show 0 ≤ (k:ℝ)^3*r by positivity]) b).trans (norm_sum_le _ _)
  have g := mul_le_mul_of_nonneg_left e a.le
  rw [Finset.mul_sum] at g
  have f := g.trans (Finset.sum_le_sum (g:=fun _ ↦ 2^26*(m:ℝ)*A) (by
    intro i o
    rw [norm_mul]
    linarith only [j i o,mul_le_mul_of_nonneg_right (h.stable o)
      (show 0 ≤ r * ‖(v i-c)*transform c n (v i)‖ by positivity)]))
  rw [Finset.sum_const,nsmul_eq_mul,show (indices k).card = k by simp [indices]] at f
  linarith only [f]

public theorem estimate (s : InfiniteReturns c) (l : 0 < n) (q : 0 < m)
    (u : clearance c n B) (p : 0 < B) (a : 0 < r)
    (d : 6 ≤ ‖dyn c m‖ * r) (y : 0 < k)
    (t : 8*(k:ℝ)^3*r ≤ B^2) (b : 2 * weights c n ≤ (2:ℝ)^k) :
    r ≤ 2^27*k*(m:ℝ)^2*error c n := by
  rw [show 2^27*k*(m:ℝ)^2*error c n = 2^27*k*m*(m*error c n) by ring]
  exact estimate_local s l q u p a d y t b (mul_pos (by positivity) (error_pos s n))
    (sample_integral s m n _)

end Rings

end
end MandelbrotArea.Periods.Pushforward
