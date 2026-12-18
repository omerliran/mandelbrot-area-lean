module

public import MandelbrotArea.PairedWork
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Real coverage using only two marked orbits at each level
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Distances
variable {x y X Y r s R S m p u M P U A B : ℝ} {j n : ℕ}

@[expose] public def budget (q : ℕ) (a c : ℝ) :=
  ∑ j ∈ Finset.range (q-1),
    max (D q (q-1) c * D q j c) 0 * (mark q (j+1) a - mark q (j+1) c)^2

variable (w : Row c q)
include w

public lemma signed_D (l : i < q) :
    0 < D q i w.record.root * D q i c := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    simp only [D]
    rw [mul_mul_mul_comm]
    apply mul_pos _ (ih (by omega))
    rw [mul_mul_mul_comm]
    exact mul_pos (by norm_num) (sign_match w (by omega) l)

public lemma pay (p : 1 ≤ K) (b : RadialBound q w.record.root c K) :
    correction q w.record.root c ≤ K^2 * budget q w.record.root c := by
  have C : Compare q w.record.root c K := ⟨p,fun _ ↦ sign_match w,b⟩
  have k := zero_le_one.trans p
  have l : q-1 < q := by have := w.pos;omega
  unfold correction budget squareSum
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i h ↦ ?_
  have u := (Finset.mem_range.mp h).trans l
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have j := mul_pos (signed_D w l) (signed_D w u)
  rw [mul_mul_mul_comm] at j
  rcases mul_pos_iff.mp j with y|y
  · rw [max_eq_left y.2.le,← abs_of_pos y.1,← abs_of_pos y.2,abs_mul,abs_mul]
    linarith only [mul_le_mul (C.derivative l) (C.derivative u)
      (abs_nonneg _) (by positivity)]
  rw [max_eq_right y.2.le,mul_zero]
  exact y.1.le

omit w

public theorem signed (p : 1 ≤ K) (u : 0 ≤ B)
    (h : ∃ᶠ q in atTop, ∃ w : Row c q, RadialBound q w.record.root c K ∧
      correction q w.record.root c ≤ B) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨f,m,v⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose U b y using fun i ↦ score_bound (v i).choose p
    (v i).choose_spec.1 (v i).choose_spec.2
  have j : Injective U := fun i k e ↦ m.injective
    ((b i).symm.trans ((congrArg period e).trans (b k)))
  have k := zero_lt_one.trans_le p
  exact ⟨(v 0).choose.infinite.infinite.exceptional_mem,
    ample_of_scores U j (K:=(2*(128*K^2+B))^2) (by positivity) fun i ↦
      (y i).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

public theorem coverage (p : 1 ≤ K) (u : 0 ≤ B)
    (h : ∃ᶠ q in atTop, ∃ w : Row c q, RadialBound q w.record.root c K ∧
      budget q w.record.root c ≤ B) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  refine signed p (mul_nonneg (sq_nonneg K) u) ?_
  exact h.mono fun _ ⟨w,e,b⟩ ↦
    ⟨w,e,(pay w p e).trans (mul_le_mul_of_nonneg_left b (sq_nonneg K))⟩

public theorem failure (f : ¬ Ample (c:ℂ)) (p : 1 ≤ K) (u : 0 ≤ B) :
    ∀ᶠ q in atTop, ∀ w : Row c q,
      (∃ i < q, K * radial q i c < radial q i w.record.root) ∨
      B < correction q w.record.root c := by
  have v := not_frequently.mp (fun h ↦ f (signed p u h).2)
  filter_upwards [v] with q a w
  by_cases h : RadialBound q w.record.root c K
  · exact Or.inr (lt_of_not_ge (fun l ↦ a ⟨w,h,l⟩))
  unfold RadialBound at h
  push Not at h
  exact Or.inl h

end Distances

end
end MandelbrotArea.Rigidity.Segment
