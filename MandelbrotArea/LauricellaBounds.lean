module

public import MandelbrotArea.LauricellaSeries
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# An explicit region of absolute convergence
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

@[expose] public def size (b : ι → ℕ) (c : ι → ℂ) := ∑ i, 2^(1+b i)*‖c i‖
@[expose] public def Small (b : ι → ℕ) (c : ι → ℂ) := size b c ≤ 1/2

public lemma major (b : ι → ℕ) (c : ι → ℂ) (m : ℕ) (d : ι → ℕ) :
    ‖term m b c d‖ ≤ 2^m * ((Nat.multinomial Finset.univ d:ℝ) *
      ∏ i, (2^(1+b i)*‖c i‖)^d i) := by
  rw [term,norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg _ _ _)]
  refine (mul_le_mul_of_nonneg_right (coeff_bound _ _ _) (norm_nonneg _)).trans_eq ?_
  simp only [mon,norm_prod,norm_pow,mul_pow,Finset.prod_mul_distrib,
    ← pow_mul,Finset.prod_pow_eq_pow_sum,total_eq,add_mul,one_mul,Finset.sum_add_distrib,pow_add]
  ring

variable (e : Small b c)
include e

public lemma Small.finite_bound (m : ℕ) (s : Finset (ι → ℕ)) :
    ∑ d ∈ s, ‖term m b c d‖ ≤ 2^m * 2 := by
  classical
  let f := fun i ↦ 2^(1+b i)*‖c i‖
  have v : ∀ i, 0 ≤ f i := fun i ↦ by unfold f;positivity
  have l : 0 ≤ size b c := Finset.sum_nonneg (fun i _ ↦ v i)
  rw [← Finset.sum_fiberwise_of_maps_to (g:=count) (t:=s.image count)
    (fun d hd ↦ Finset.mem_image_of_mem count hd)]
  refine le_trans (b:=∑ k ∈ s.image count, (2:ℝ)^m*(1/2:ℝ)^k) ?_ ?_
  · apply Finset.sum_le_sum
    intro k _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l e k) (by positivity))
    change _ ≤ (2:ℝ)^m * (∑ i, f i)^k
    rw [Finset.sum_pow_eq_sum_piAntidiag,Finset.mul_sum]
    apply (Finset.sum_le_sum (fun d _ ↦ major b c m d)).trans
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro d hd
      exact Finset.mem_piAntidiag.mpr ⟨(Finset.mem_filter.mp hd).2,fun i _ ↦ Finset.mem_univ i⟩
    · intro d _ _
      exact (norm_nonneg _).trans (major b c m d)
  rw [← Finset.mul_sum]
  have a := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (a.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans_eq
    (a.tsum_eq.trans (by norm_num))

public lemma Small.absolute (m : ℕ) : Summable fun d ↦ ‖term m b c d‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (e.finite_bound m)

public lemma Small.summable (m : ℕ) : Summable (term m b c) :=
  (e.absolute m).of_norm

public lemma Small.bound (m : ℕ) : ‖series m b c‖ ≤ 2^m * 2 :=
  (norm_tsum_le_tsum_norm (e.absolute m)).trans
    ((e.absolute m).tsum_le_of_sum_le (e.finite_bound m))

end
end MandelbrotArea.Lauricella
