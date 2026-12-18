module

public import MandelbrotArea.Approach
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The one-sided slope at the real endpoint

The left difference quotient tends either to half the first moment
of the period areas or to positive infinity.
-/

open Filter Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def quotient (x : ℝ) :=
  ((∑' q, area q) - (2 * L x - 4 * L (x^2))) / (1-x)

private def part (x : ℝ) (q : ℕ) :=
  area q * (∑ i ∈ Finset.range q, x^i) / (1+x^q)

private lemma part_bounds {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (q : ℕ) :
    0 ≤ part x q ∧ part x q ≤ area q * q := by
  have a := area_nonneg q
  have b : (∑ i ∈ Finset.range q, x^i) ≤ q := by
    simpa using Finset.sum_le_sum (s := Finset.range q)
      (fun i _ ↦ pow_le_one₀ hx h1 (n := i))
  unfold part
  exact ⟨by positivity, (div_le_self (by positivity)
    (le_add_of_nonneg_right (by positivity))).trans (mul_le_mul_of_nonneg_left b a)⟩

private lemma part_limit (q : ℕ) :
    Tendsto (fun x ↦ part x q) (𝓝[<] 1) (𝓝 (area q * q / 2)) := by
  have t : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have l := tendsto_finsetSum (Finset.range q) (fun i _ ↦ t.pow i)
  have p := (t.pow q).const_add 1
  have a := (l.const_mul (area q)).div p (by norm_num)
  simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,one_add_one_eq_two] at a
  exact a

private lemma all_parts {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    HasSum (part x) (quotient x) := by
  rw [quotient,endpoint_error hx h1]
  have h := (loss_sum hx h1.le).hasSum.div_const (1-x)
  refine h.congr_fun ?_
  intro q
  unfold part loss
  rw [← geom_sum_mul_neg]
  have p := sub_pos.mpr h1
  field_simp

public theorem finite_slope (sm : Summable (fun q ↦ area q * q)) :
    Tendsto quotient (𝓝[<] 1) (𝓝 ((∑' q, area q * q)/2)) := by
  rw [← tsum_div_const]
  have near : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 := Ioo_mem_nhdsLT zero_lt_one
  have lim : Tendsto (fun x ↦ ∑' q, part x q) (𝓝[<] 1)
      (𝓝 (∑' q, area q * q / 2)) := by
    refine tendsto_tsum_of_dominated_convergence sm part_limit ?_
    filter_upwards [near] with x hx q
    have h := part_bounds hx.1.le hx.2.le q
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  exact lim.congr' (near.mono fun _ h ↦ (all_parts h.1.le h.2).tsum_eq)

public theorem infinite_slope (ns : ¬ Summable (fun q ↦ area q * q)) :
    Tendsto quotient (𝓝[<] 1) atTop := by
  refine Filter.tendsto_atTop.mpr fun C ↦ ?_
  have ex : ∃ s : Finset ℕ, 2*C < ∑ q ∈ s, area q * q := by
    by_contra! h
    exact ns (summable_of_sum_le (fun q ↦ mul_nonneg (area_nonneg q) (Nat.cast_nonneg _)) h)
  obtain ⟨s,hs⟩ := ex
  have lim := tendsto_finsetSum s (fun i _ ↦ part_limit i)
  rw [← Finset.sum_div] at lim
  have low : C < (∑ q ∈ s, area q * q)/2 := by linarith
  filter_upwards [lim.eventually_const_lt low, Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)]
    with x h hx
  have sum := all_parts hx.1.le hx.2
  apply h.le.trans
  rw [← sum.tsum_eq]
  exact sum.summable.sum_le_tsum _ (fun q _ ↦ (part_bounds hx.1.le hx.2.le q).1)

end
end MandelbrotArea.Periods
