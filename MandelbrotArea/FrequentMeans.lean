module

public import MandelbrotArea.FormalTrace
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
Lower bounds for running means from a convolution inequality
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Means

variable {a : ℕ → ℝ} {t y B ε : ℝ}

lemma initial (p : 0 < t) (l : t < 1)
    (h : ∀ᶠ n : ℕ in atTop, n * a n ≤ t * ∑ j ∈ Finset.range n, a j) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, a n ≤ B := by
  obtain ⟨N,v⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  obtain ⟨K,k⟩ := ((Finset.range N).finite_toSet.image a).bddAbove
  let B := max K 1
  have r : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨B,r,fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n N with d|d
    · exact (k ⟨n,Finset.mem_range.mpr d,rfl⟩).trans (le_max_left _ _)
    obtain ⟨x,w⟩ := v _ d
    have z := Finset.sum_le_card_nsmul (Finset.range n) a B
      (fun j m ↦ ih j (Finset.mem_range.mp m))
    rw [Finset.card_range,nsmul_eq_mul] at z
    have u : 0 < (n:ℝ) := by exact_mod_cast w
    exact le_of_mul_le_mul_left (x.trans ((mul_le_mul_of_nonneg_left z p.le).trans
      (mul_le_of_le_one_left (by positivity) l.le))) u

lemma improve (p : 0 < t) (l : t < y) (r : 0 < B)
    (h : ∀ᶠ n : ℕ in atTop, n * a n ≤ t * ∑ j ∈ Finset.range n, a j)
    (b : ∀ᶠ n : ℕ in atTop, a n ≤ B) : ∀ᶠ n : ℕ in atTop, a n ≤ y*B := by
  obtain ⟨N,v⟩ := eventually_atTop.mp b
  let A := ∑ j ∈ Finset.range N, a j
  have d : Tendsto (fun n : ℕ ↦ t*A/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h,eventually_ge_atTop N,eventually_gt_atTop 0,
    d.eventually (gt_mem_nhds (show 0 < (y-t)*B from mul_pos (sub_pos.mpr l) r))]
    with n w e o q
  have u : 0 < (n:ℝ) := by exact_mod_cast o
  have f : (∑ j ∈ Finset.range n, a j) ≤ A+n*B := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
    have z := Finset.sum_le_card_nsmul (Finset.range j) (fun i ↦ a (N+i)) B
      (fun i _ ↦ v _ (Nat.le_add_right _ _))
    rw [Finset.card_range,nsmul_eq_mul] at z
    rw [Finset.sum_range_add,Nat.cast_add]
    exact add_le_add le_rfl (z.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) r.le))
  exact le_of_mul_le_mul_left (w.trans ((mul_le_mul_of_nonneg_left f p.le).trans
    (by linarith only [(div_lt_iff₀ u).mp q]))) u

public theorem large (p : 0 < t) (l : t < 1) (e : 0 < ε)
    (z : ∃ᶠ n : ℕ in atTop, ε ≤ a n) :
    ∃ᶠ n : ℕ in atTop, t * (∑ j ∈ Finset.range n, a j) < n * a n := by
  by_contra! h
  obtain ⟨y,u,v⟩ := exists_between l
  have x := p.trans u
  obtain ⟨B,b,k⟩ := initial p l h
  have f (i : ℕ) : ∀ᶠ n : ℕ in atTop, a n ≤ y^i * B := by
    induction i with
    | zero => simpa using Eventually.of_forall k (f:=atTop)
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact improve p u (by positivity) h ih
  obtain ⟨i,j⟩ := exists_pow_lt_of_lt_one (div_pos e b) v
  obtain ⟨n,s,w⟩ := (z.and_eventually (f i)).exists
  exact ((lt_div_iff₀ b).mp j).not_ge (s.trans w)

end Means

end
end MandelbrotArea.Periods.Susceptibility
