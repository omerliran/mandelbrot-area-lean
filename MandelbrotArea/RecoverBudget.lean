module

public import MandelbrotArea.RecoverEnergy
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The strict finite energy inequality and the limiting deficit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

open MeasureTheory

variable {N : ℕ}

@[expose] public def inside (A : Data) (n : ℕ) :=
  ∑ a ∈ roots (n-1), ‖A n a.val‖^2 / ((n:ℝ) * duration a)

public lemma inside_eq (n : ℕ) : inside residue n = row n := by
  rw [row,← image_roots,Finset.sum_image Subtype.val_injective.injOn]
  rfl

public lemma Agree.interior (h : Agree A B N) (l : n ≤ N) : inside A n = inside B n := by
  unfold inside
  apply Finset.sum_congr rfl
  intro a t
  cases n with
  | zero => simp
  | succ n =>
    change a ∈ roots n at t
    have b := h a _ (root_positive t) ((root_eq t).le.trans l)
    rw [root_eq t] at b
    rw [b]

/-- A function of the ordinary residues in the first N rows. -/
@[expose] public def budget (A : Data) (N : ℕ) :=
  (∑ n ∈ Finset.range (2^N-1), ‖read A N n‖^2 / (n:ℝ)) +
  ∑ n ∈ Finset.range (N+1), inside A n

public theorem budget_eq (h : Agree A residue N) :
    budget A N = (∑ n ∈ Finset.range (2^N-1), weight n) +
      ∑ n ∈ Finset.range (N+1), row n := by
  unfold budget
  congr 1
  · apply Finset.sum_congr rfl
    intro n t
    have l := Finset.mem_range.mp t
    rw [← outer_eq,outer,read_through h (by omega),exterior (lt_depth n)]
  · exact Finset.sum_congr rfl fun i t ↦ by
      rw [h.interior (Nat.le_of_lt_succ (Finset.mem_range.mp t)),inside_eq]

public lemma self_agree (N : ℕ) : Agree residue residue N := fun _ _ _ _ ↦ rfl

public lemma strict_exterior (k : ℕ) : ∑ n ∈ Finset.range k, weight n < F 1 := by
  have t := factor_strict k
  rw [area_endpoint,factor_eq] at t
  push_cast at t
  exact (sub_lt_sub_iff_left _).mp (lt_of_mul_lt_mul_left t Real.pi_pos.le)

public theorem strict (h : Agree A residue N) :
    budget A N < 1 - volume.real exceptional/π := by
  rw [budget_eq h,deficit,mul_div_cancel_left₀ _ Real.pi_pos.ne',
    show 1 - (1 - F 1 - ∑' n, row n) = F 1 + ∑' n, row n by ring]
  exact add_lt_add_of_lt_of_le (strict_exterior _)
    (row_total.summable.sum_le_tsum _ fun n _ ↦ row_nonneg n)

public theorem finite_inequality (h : Agree A residue N) : budget A N < 1 :=
  (strict h).trans_le (sub_le_self _ (by positivity))

public theorem limit :
    Tendsto (budget residue) atTop (𝓝 (1 - volume.real exceptional/π)) := by
  have t : Tendsto (fun n : ℕ ↦ 2^n-1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_sub_one_of_lt Nat.lt_two_pow_self) tendsto_id
  have u : Tendsto (fun n : ℕ ↦ n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id
  rw [← total.tsum_eq, show both = fun n ↦ outer residue n + row n from rfl,
    exterior_sum.summable.tsum_add row_total.summable,
    show outer residue = weight from funext outer_eq]
  apply ((weight_sum.hasSum.tendsto_sum_nat.comp t).add
    (row_total.summable.hasSum.tendsto_sum_nat.comp u)).congr'
  exact Eventually.of_forall fun n ↦ (budget_eq (self_agree n)).symm

public theorem null_iff_saturation :
    volume exceptional = 0 ↔ Tendsto (budget residue) atTop (𝓝 1) := by
  rw [full_iff,total.tsum_eq]
  exact ⟨fun h ↦ h ▸ limit,fun h ↦ tendsto_nhds_unique limit h⟩

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
