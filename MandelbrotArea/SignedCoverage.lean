module

public import MandelbrotArea.SignedSums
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
# An arithmetic sign test on each inverse itinerary

The two tests use only sums and products of the marked real
points. The second is required only where the terminal partial
sum has the same sign as the full spatial derivative.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

@[expose] public def remainder (q i : ℕ) (t : ℝ) :=
  2 * priceSum q i t - weightedSum q i t / prefixD q i t

@[expose] public def Nonnegative (q i : ℕ) (t : ℝ) :=
  0 ≤ priceSum q i t ∧
    (0 < D q i t * prefixD q i t → 0 ≤ remainder q i t)

public theorem orientation (h : Shadow t q z) (l : i < q) :
    0 < D q i t * prefixD q i t ↔ 0 < 1-v q i t := by
  rw [← gain_eq h l,← mul_assoc,← sq]
  exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (D_ne h l))

public theorem transfer_eq (h : Shadow t q z) (l : i < q) (p : 0 < 1-v q i t) :
    transfer q i t = -2 * remainder q i t * (1-v q i t) := by
  have y := D_ne h l
  have e := acceleration_eq h l
  rw [transfer,remainder,rate_eq h l,← gain_eq h l]
  field_simp
  linear_combination -e

public lemma remainder_eq (q i : ℕ) (t : ℝ) :
    remainder q i t = ∑ j ∈ Finset.range i,
      price q j t * (2 - prefixD q j t / prefixD q i t) := by
  rw [remainder,priceSum,weightedSum,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

public theorem signs_iff (h : Shadow t q z) (p : 0 < q) :
    Nonnegative q (q-1) t ↔ Cost q t 0 := by
  have l : q-1 < q := by omega
  rw [Nonnegative,Cost,orientation h l,rate_eq h l]
  refine and_congr (by constructor <;> intro <;> linarith) ?_
  exact forall_congr' fun u ↦ by
    rw [transfer_eq h l u,zero_mul]
    constructor
    · intro h₁
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) u.le
    · intro h₁
      exact le_of_not_gt fun k ↦ (mul_pos (by linarith : 0 < -2 * remainder q (q-1) t) u).not_ge h₁

@[expose] public def Ordered (w : Row c q) :=
  ∀ t ∈ Ioo c w.record.root, Nonnegative q (q-1) t

public theorem Ordered.bound {w : Row c q} (v : Ordered w) :
    Controlled w 0 := by
  refine ⟨0,by simp,fun x hx ↦ ?_⟩
  exact (signs_iff (along w (Ioo_subset_Icc_self hx)).exists.choose_spec w.pos).mp (v x hx)

public theorem signed_coverage (h : ∃ᶠ q in atTop, ∃ w : Row c q, Ordered w) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) :=
  coverage (K:=0) (h.mono fun _ ⟨w,v⟩ ↦ ⟨w,v.bound⟩)

public theorem signed_failure (h : ¬Ample (c:ℂ)) (K : ℝ) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃ t ∈ Ioo c w.record.root,
      (w.record.root-c)*priceSum q (q-1) t < -K ∨
      (0 < D q (q-1) t * prefixD q (q-1) t ∧
        (w.record.root-c)*remainder q (q-1) t < -2*K) := by
  filter_upwards [failure h (4*K)] with q l w
  obtain ⟨t,m,v⟩ := l w
  obtain ⟨x,u⟩ := (along w (Ioo_subset_Icc_self m)).exists
  have p := w.pos
  have d : q-1 < q := by omega
  refine ⟨t,m,?_⟩
  rcases v with a|⟨b,e⟩
  · rw [rate_eq u d] at a
    left; linarith
  · rw [transfer_eq u d b,← mul_assoc] at e
    exact Or.inr ⟨(orientation u d).mpr b,by linarith [lt_of_mul_lt_mul_right e b.le]⟩

end
end MandelbrotArea.Rigidity.Segment
