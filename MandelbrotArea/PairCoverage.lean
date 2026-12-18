module

public import MandelbrotArea.PairCurvature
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
# Bounding signed terms with the smallest mark
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

variable {n j : ℕ}

/-- The charge at a mark can have either sign. -/
@[expose] public def charge (q n : ℕ) (t : ℝ) :=
  pairRow q n t / D q n t

@[expose] public def losses (q n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, max 0 (-charge q j t) / (mark q (j+1) t)^2

public lemma charge_eq (h : Shadow t q z) (l : n < q) :
    charge q n t = 4 * priceSum q n t * (1-v q n t) + acc q n t / 2 := by
  rw [charge,pairRow,← gain_eq h l,div_eq_iff (D_ne h l)]
  linear_combination -1/2 * acceleration_eq h l

public lemma weighted_pairs (h : Shadow t q z) (l : n < q) :
    4 * pairs q n t = ∑ j ∈ Finset.range n, charge q j t / (mark q (j+1) t)^2 := by
  rw [pairs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j a
  have b := (Finset.mem_range.mp a).trans l
  have m := D_ne h b
  have r := mark_ne h (i:=j) (by have := Finset.mem_range.mp a; omega)
  rw [charge,D]
  field_simp
  ring

public lemma losses_bound (h : Shadow t q z) (l : n < q) :
    -(4 * pairs q n t) ≤ losses q n t := by
  rw [weighted_pairs h l,← Finset.sum_neg_distrib,losses]
  exact Finset.sum_le_sum (fun _ _ ↦ by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

public theorem bend_eq (h : Shadow t q z) (l : n < q) :
    bend q n t = -2 * (charge q n t + (mark q n t-t) * (4*pairs q n t)) := by
  rw [bend,rate_eq h l,charge_eq h l]
  have a := pair_sum h l
  rw [rate_eq h l] at a
  linear_combination 2*(t-mark q n t)*a

public lemma least_square (w : Row c q) (p : t ∈ Icc c w.record.root) (l : j < q-1) :
    mark q (q-1) t -t < mark q (j+1) t ^ 2 := by
  have k := least_mark w l p
  rw [mark_step (along w p).exists.choose_spec l] at k
  linarith only [k]

@[expose] public def Paid (q : ℕ) (t : ℝ) :=
  ∃ j < q-1, mark q (j+1) t ^ 2 * losses q (q-1) t ≤ charge q (q-1) t

public theorem paid_bend (w : Row c q) (p : t ∈ Ioo c w.record.root)
    (u : Paid q t) : bend q (q-1) t ≤ 0 := by
  obtain ⟨j,b,l⟩ := u
  have h := (along w (Ioo_subset_Icc_self p)).exists.choose_spec
  have d : q-1 < q := by have := w.pos; omega
  have e := least_square w (Ioo_subset_Icc_self p) b
  have a := sub_pos.mpr (above_parameter w (Ioo_subset_Ico_self p))
  have z : 0 ≤ losses q (q-1) t := by unfold losses; positivity
  rw [bend_eq h d]
  linarith only [l,mul_le_mul_of_nonneg_right e.le z,
    mul_le_mul_of_nonneg_left (losses_bound h d) a.le]

public theorem pair_coverage
    (p : ∃ᶠ q in atTop, ∃ w : Row c q, ∀ t ∈ Ioo c w.record.root, Paid q t) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  apply profile_coverage (B:=0)
  refine p.mono ?_
  rintro q ⟨w,h⟩
  exact ⟨w,0,0,le_rfl,le_rfl,by simp,fun t b _ ↦ by simpa using paid_bend w b (h t b)⟩

end
end MandelbrotArea.Rigidity.Segment
