module

public import MandelbrotArea.VisitSpacing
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
# Total derivative on the way to half the radius

A record can decrease only by an amount paid for by its dynamical
derivative. The other visits may be omitted from the estimate.
All bounds are finite and no rate of recurrence is assumed.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

@[expose] public def selected (c : ℂ) (R : ℝ) (i : ℕ) :=
  ‖critical i c‖ < R ∧ ∀ j < i, ‖critical i c‖ < ‖critical j c‖

open scoped Classical in
@[expose] public def amount (c : ℂ) (R : ℝ) (i : ℕ) :=
  if selected c R i then ‖dyn c i‖ else 0

public lemma amount_nonneg (c : ℂ) (R : ℝ) (i : ℕ) : 0 ≤ amount c R i := by
  unfold amount
  split <;> positivity

public theorem mass_remaining (a : c ∈ M) (h : c ∈ frontier (body c)) (p : 0 < R) (n : ℕ) :
    clearance c n (R-4*R^2*∑ i ∈ Finset.range n, amount c R i) := by
  classical
  induction n with
  | zero => exact fun _ t ↦ (Nat.not_lt_zero _ t).elim
  | succ n ih =>
    let S := R-4*R^2*∑ i ∈ Finset.range n, amount c R i
    have l : S ≤ R := sub_le_self _ (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ amount_nonneg _ _ _))
    intro i u
    rw [Finset.sum_range_succ,mul_add,← sub_sub]
    have t := mul_nonneg (by positivity : 0 ≤ 4*R^2) (amount_nonneg c R n)
    change S-_ ≤ _
    rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|v
    · by_cases d : S ≤ ‖critical i c‖
      · exact (sub_le_self _ t).trans d
      have v := lt_of_not_ge d
      have m : selected c R i := ⟨v.trans_le l,fun j g ↦ v.trans_le (ih _ g)⟩
      have b : 0 < S := lt_of_le_of_lt (norm_nonneg _) v
      have y := record_loss a h b ih
      rw [amount,ite_eq_left m]
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.le l 2) (norm_nonneg (dyn c i))]
    exact (sub_le_self _ t).trans (ih _ v)

public theorem mass (h : InfiniteReturns c) (p : 0 < R) (u : i < n)
    (v : ‖critical i c‖ ≤ R/2) :
    1 ≤ 8*R*∑ j ∈ Finset.range n, amount c R j := by
  have w := mass_remaining h.exceptional_mem.1 (Contraction.value_boundary h) p n i u
  apply le_of_mul_le_mul_left _ p
  linarith

public theorem ordered {L₀ : ℕ} (h : InfiniteReturns c) (p : 0 < R)
    (a : clearance c (L₀-1) (5*R)) (u : i < j) (b : j-i < L₀) (v : 0 < amount c R j) :
    2*amount c R i ≤ amount c R j := by
  classical
  unfold amount at *
  split at v
  next m =>
    rw [ite_eq_left m]
    split
    next k => exact doubling h p u (fun _ d ↦ a _ (by omega)) k.1.le m.1.le
    linarith
  exact (lt_irrefl _ v).elim

end
end MandelbrotArea.Periods.Renorm.Visits
