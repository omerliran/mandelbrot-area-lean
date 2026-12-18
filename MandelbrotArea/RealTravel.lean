module

public import MandelbrotArea.LevelTravel
public import MandelbrotArea.IntervalTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A real variant with no summand independent of the signed tail

A Cauchy inequality separates off the entire interval estimate.
Only the second and fourth powers of normalized tails are needed
to dominate the remaining sum, even for unbounded periods.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


open RealBounds

variable {c k t : ℝ} {q : ℕ} {z : ℂ}

@[expose] public def squares (c z : ℂ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, (t * (relative c z n i)^2 + 2*relative c z n i)^2

public lemma cs (c z : ℂ) (n : ℕ) (t : ℝ) :
    (sumCost c z n t)^2 ≤ 4*(∑ i ∈ Finset.range n, Interval.normalized c z i ^ 2)*
      squares c z n t := by
  let f (i : ℕ) := t * (relative c z n i)^2 + 2*relative c z n i
  have e : sumCost c z n t = 2*∑ i ∈ Finset.range n, Interval.normalized c z i * f i := by
    rw [sumCost,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold part Interval.normalized Interval.rowWeight f
    ring
  rw [e,mul_pow,show (2:ℝ)^2 = 4 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by norm_num)

public lemma real_cost (w : Row c q) (h : Shadow c q z)
    (u : 1 < k) (b : Interval.margin c q k)
    (l : 2048*squares c z (q-1) t ≤ (k-1)^2) :
    64*sumCost c z (q-1) t ≤ 1 := by
  have e := cs c z (q-1) t
  have m := Interval.budget w h u b
  have d := mul_le_mul_of_nonneg_left l
    (show 0 ≤ ∑ i ∈ Finset.range (q-1), Interval.normalized c z i ^ 2 by positivity)
  by_contra! r
  have f := one_lt_pow₀ r (by decide : 2 ≠ 0)
  linarith only [e,m,d,f]

@[expose] public def Meets (c : ℝ) (q : ℕ) (z : ℂ) :=
  partialSum c z (q-1) ≠ 0 ∧ ∃ k t : ℝ, 1 < k ∧ Interval.margin c q k ∧
    2 ≤ t ∧ 8 ≤ t*(k-1) ∧ 64*sumCost c z (q-1) t ≤ 1

public lemma matches_inverse (w : Row c q) (h : Shadow c q z) (g : Meets c q z) :
    ∃ R f, CentralInverse c (q-1) R f ∧ f 0 = z ∧ Qualified c z (q-1) R := by
  obtain ⟨p,k,t,a,b,l,v,u⟩ := g
  have m := w.pullback a b
  obtain ⟨f,r,j⟩ := m.branch
  have y := abs_pos.mpr w.track.nonzero
  have d := lt_mul_of_one_lt_left y a
  have o : CentralInverse c (q-1) (k*|Q c q|) f :=
    ⟨y.trans d,fun _ e ↦ (j _ e).2,fun _ e ↦ (j _ e).1⟩
  rw [w.value] at r
  refine ⟨_,_,o,(Shadow.of_inverse o r d).unique h,p,t,l,?_,u⟩
  rw [derivative,gain_state]
  change 8*‖(c:ℂ)-z‖*realWeight c z q ≤ _
  linarith [mul_le_mul_of_nonneg_left (Interval.displacement w h a b) (by linarith : 0 ≤ t),
    mul_le_mul_of_nonneg_right v (show 0 ≤ realWeight c z q*‖(c:ℂ)-z‖ by
      unfold realWeight; positivity)]

public theorem real_coverage (h : ∃ᶠ q in atTop, Row c q ∧
    ∃ z, Shadow c q z ∧ Meets c q z) : (c:ℂ) ∈ exceptional ∧ Ample c := by
  refine ⟨h.exists.choose_spec.1.infinite.infinite.exceptional_mem,coverage
    (show 0 < (128:ℝ) by norm_num) (frequently_atTop.mpr ?_)⟩
  intro i
  obtain ⟨q,d,w,z,l,b⟩ := frequently_atTop.mp h (i+1)
  obtain ⟨R,f,t,r,v⟩ := matches_inverse w l b
  refine ⟨q-1,by omega,R,f,t,?_⟩
  rw [r]
  exact ⟨fun e ↦ (l.right w).ne (by rw [← e,Complex.ofReal_re]),v,l.phase w⟩

end
end MandelbrotArea.Rigidity.Moving
