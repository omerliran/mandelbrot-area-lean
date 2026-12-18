module

public import MandelbrotArea.PolynomialZeta
public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An ordinary Dirichlet series with natural number coefficients

For an admissible polynomial all lattice sublevel sets are finite.
The nth coefficient counts representations of n on the nonnegative
integer lattice.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section

open PolynomialGrid MvPolynomial

variable {ι : Type} {q : MvPolynomial ι ℤ}

@[expose] public def value (q : MvPolynomial ι ℤ) (x : ι → ℕ) := (evalZ q x).toNat
@[expose] public def fiber (q : MvPolynomial ι ℤ) (n : ℕ) := value q ⁻¹' {n}
@[expose] public def reps (q : MvPolynomial ι ℤ) (n : ℕ) : ℂ := (fiber q n).ncard

namespace OnLattice

variable (h : OnLattice q)
include h

public lemma value_eq (x : ι → ℕ) : (value q x : ℤ) = evalZ q x :=
  Int.toNat_of_nonneg (zero_le_one.trans (h.lattice x))

public theorem finite (n : ℕ) : {x | value q x ≤ n}.Finite := by
  have t := h.absolute.tendsto_cofinite_zero.eventually_lt_const
    (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)
  change {x | coefficient q x < 1 / ((n:ℝ)+1)}ᶜ.Finite at t
  refine t.subset ?_
  intro x hx
  change value q x ≤ n at hx
  change ¬coefficient q x < 1 / ((n:ℝ)+1)
  apply not_lt.mpr
  refine one_div_le_one_div_of_le (zero_lt_one.trans_le (h.lower x)) ?_
  have p := h.value_eq x
  have l : evalZ q x ≤ (n:ℤ) := p ▸ (by exact_mod_cast hx : (value q x:ℤ) ≤ n)
  exact le_trans (by exact_mod_cast l : (evalZ q x:ℝ) ≤ n) (le_add_of_nonneg_right zero_le_one)

public theorem finite_fiber (n : ℕ) : (fiber q n).Finite :=
  (h.finite n).subset fun _ e ↦ (show value q _ = n from e).le

public theorem zero : reps q 0 = 0 := by
  have e : fiber q 0 = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro x hx
    change value q x = 0 at hx
    have a := h.value_eq x
    rw [hx] at a
    have l := h.lattice x
    omega
  simp [reps,e]

public lemma power_fiber {n : ℕ} (x : fiber q n) (s : ℂ) :
    power q x s = (n:ℂ) ^ (-s) := by
  have e : value q x = n := x.property
  rw [power,← h.value_eq,e]
  push_cast
  rfl

public lemma term_eq (s : ℂ) (n : ℕ) :
    LSeries.term (reps q) s n = ∑' x : fiber q n, power q x s := by
  simp_rw [LSeries.term_def₀ h.zero,h.power_fiber,tsum_const,Nat.card_coe_set_eq,nsmul_eq_mul,reps]

public theorem dirichlet {s : ℂ} (hs : 1 ≤ s.re) : LSeriesHasSum (reps q) s (Z q s) := by
  refine ((h.summable hs).hasSum.tsum_fiberwise (value q)).congr_fun ?_
  exact fun n ↦ h.term_eq s n

public theorem lseries {s : ℂ} (hs : 1 ≤ s.re) : Z q s = LSeries (reps q) s :=
  (h.dirichlet hs).LSeries_eq.symm

public theorem summable_iff (s : ℂ) : Summable (fun x ↦ power q x s) ↔
    LSeriesSummable (reps q) s := by
  rw [← summable_norm_iff,LSeriesSummable,← summable_norm_iff (f := LSeries.term (reps q) s)]
  have u : ∀ x, ∃! n, x ∈ fiber q n := by
    intro x
    exact ⟨value q x,rfl,fun _ e ↦ (show value q x = _ from e).symm⟩
  rw [summable_partition (fun _ ↦ norm_nonneg _) u, and_iff_right (show
    ∀ n, Summable (fun x : fiber q n ↦ ‖power q x s‖) from fun n ↦ by
      have := (h.finite_fiber n).to_subtype
      let := Fintype.ofFinite (fiber q n)
      exact (hasSum_fintype _).summable)]
  change _ ↔ Summable (fun n ↦ ‖LSeries.term (reps q) s n‖)
  simp_rw [h.term_eq,h.power_fiber,tsum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast]

end OnLattice

end
end MandelbrotArea.PositiveZeta
