module

public import MandelbrotArea.TreeArithmeticEntire
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.TaylorSeries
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separation of consecutive terms on large circles
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

namespace Arithmetic

/-- A circle on which every term to the left grows by at least eight
per step and every term to the right decays by at least eight. -/
public structure Circle (c : ℂ) (n : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  left : ∀ j < n, 16*‖critical j c‖ ≤ R
  right : ∀ j ≥ n, 4*R ≤ ‖critical j c‖

public lemma rapid_step (y : 65+‖c‖ ≤ ‖critical i c‖) :
    64*‖critical i c‖ ≤ ‖critical (i+1) c‖ := by
  have e := norm_sub_norm_le (critical i c ^ 2) (-c)
  rw [norm_pow,norm_neg,sub_neg_eq_add] at e
  change _ ≤ ‖critical i c ^ 2 + c‖
  nlinarith [norm_nonneg c]

public lemma rapid_later (s : c ∉ M) :
    ∃ N, ∀ i ≥ N, ∀ j > i, 64*‖critical i c‖ ≤ ‖critical j c‖ := by
  obtain ⟨N,t⟩ := eventually_atTop.mp ((escape_large s).eventually
    (eventually_ge_atTop (65+‖c‖)))
  refine ⟨N,fun i v j l ↦ ?_⟩
  induction j, l using Nat.le_induction with
  | base => exact rapid_step (t i v)
  | succ j u ih =>
    have h : 64*‖critical j c‖ ≤ ‖critical (j+1) c‖ := rapid_step (t j (by omega))
    linarith only [h,ih,norm_nonneg (critical j c)]

public theorem circles (s : c ∉ M) : ∀ᶠ n in atTop, ∃ R, Circle c n R := by
  obtain ⟨N,u⟩ := rapid_later s
  have d : ∀ᶠ n in atTop, ∀ j ∈ Finset.range N, ‖critical j c‖ ≤ ‖critical n c‖ :=
    (eventually_all_finset _).mpr fun j _ ↦
      (escape_large s).eventually (eventually_ge_atTop _)
  obtain ⟨K,t⟩ := eventually_atTop.mp (d.and (eventually_ge_atTop N))
  filter_upwards [eventually_gt_atTop K] with n b
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨p,l⟩ := t i (by omega)
  have k := norm_pos_iff.mpr (escape_nonzero s i)
  refine ⟨16*‖critical i c‖,by positivity,?_,?_⟩
  · intro j v
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases lt_or_ge j N with e|e
    · exact p _ (Finset.mem_range.mpr e)
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ v) with w|w
    · linarith only [u j e i w,norm_nonneg (critical j c)]
    rw [w]
  · intro j v
    linarith only [u i l j v]

variable {R : ℝ}

namespace Circle
variable (e : Circle c n R) (s : c ∉ M) (hz : ‖z‖ = R)
include e s hz

public lemma up (l : i < n) :
    8*‖weightedTerm c z i‖ ≤ ‖weightedTerm c z (i+1)‖ := by
  have p := norm_pos_iff.mpr (escape_nonzero s i)
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖critical i c‖ by positivity)
  rw [adjacent s,hz]
  linarith only [mul_le_mul_of_nonneg_right (e.left _ l) (norm_nonneg (weightedTerm c z i))]

public lemma down (l : n ≤ i) :
    8*‖weightedTerm c z (i+1)‖ ≤ ‖weightedTerm c z i‖ := by
  apply le_of_mul_le_mul_left _ e.pos
  have d := adjacent s z i
  rw [hz] at d
  linarith only [d,mul_le_mul_of_nonneg_right (e.right _ l) (norm_nonneg (weightedTerm c z (i+1)))]

end Circle

end Arithmetic

end
end MandelbrotArea.Periods.Susceptibility
