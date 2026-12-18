module

public import MandelbrotArea.PushBandLoss
public import MandelbrotArea.PushCritical
public import MandelbrotArea.CubicCenter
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
# A finite certificate against cancellation using a function peaking at the critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits

public lemma sample_first (u : D 0 = 1) (l : 0 < n) (p : P (X 0) = 1)
    (v : 0 ≤ ε) (q : ∀ i, 0 < i → i < n → ‖P (X i)‖ ≤ ε) :
    1 ≤ ‖sample P n X D‖ + ε * total n D := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  let f i := D (i+1) * P (X (i+1))
  have y : sample P (m+1) X D = (∑ i ∈ Finset.range m, f i)+1 := by
    rw [sample,Finset.sum_range_succ',p,u,mul_one]
  have t : ‖∑ i ∈ Finset.range m, f i‖ ≤ ε * total (m+1) D := by
    apply (norm_sum_le _ _).trans
    rw [total,Finset.sum_range_succ,Finset.sum_range_succ',mul_add,mul_add,Finset.mul_sum]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply Finset.sum_le_sum
    intro i h
    rw [show f i = _ from rfl,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (q _ (Nat.succ_pos _)
      (Nat.succ_lt_succ (Finset.mem_range.mp h))) (norm_nonneg _)
  have h := norm_sub_le (sample P (m+1) X D) (∑ i ∈ Finset.range m, f i)
  rw [y,add_sub_cancel_left,norm_one] at h
  rw [y]
  exact h.trans (add_le_add le_rfl t)

public structure Peak (c : ℂ) (n : ℕ) (P : ℂ → ℂ) (A ε : ℝ) : Prop where
  entire : Differentiable ℂ P
  value : P c = 1
  factor : 1 ≤ A
  bound : ∀ z ∈ closedBand, ‖P z‖ ≤ A
  pos : 0 ≤ ε
  tail : ∀ i, 0 < i → i < n → ‖P (critical i c)‖ ≤ ε

public lemma total_eq (c : ℂ) (n : ℕ) : total n (invDyn c) = weights c n := by
  simp only [total,invDyn,norm_inv,weights]

namespace Peak
variable (h : Peak c n P A ε) (s : InfiniteReturns c)
include h s

public theorem inequality (l : 0 < n) :
    1 ≤ 5*A*(‖signed n (invDyn c)‖+‖invDyn c n‖) + ε * weights c n := by
  have u := chain s.nonzero n
  have j : ‖c‖ ≤ 2 := critical_bound s.exceptional_mem.1 0
  have v := u.sample_bound j rfl (fun i _ ↦ critical_bound s.exceptional_mem.1 i)
    h.entire (zero_le_one.trans h.factor) h.bound
  rw [← total_eq]
  exact (sample_first u.start l h.value h.pos h.tail).trans (add_le_add v le_rfl)

public theorem detects (l : 0 < n) (v : ε*((n:ℝ)+1)^4 ≤ 1/2)
    (d : 20*A*‖invDyn c n‖ ≤ 1) : 1 ≤ 20*A*‖signed n (invDyn c)‖ := by
  have t := (mul_le_mul_of_nonneg_left (no_short s n).mass h.pos).trans v
  linarith only [t,d,h.inequality s l]

end Peak

end
end MandelbrotArea.Periods.Pushforward
