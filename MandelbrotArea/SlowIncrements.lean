module

public import MandelbrotArea.AreaIncrements
public import MandelbrotArea.CutoffLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Divergent moments of the positive increments

Taking the best of all earlier meshes cannot accelerate these
approximations beyond the two bounds.
-/

open Filter Set Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

open Periods

@[expose] public def momentCost (d : ℕ → ℕ) (k n : ℕ) := (n:ℝ)^k * jump d n

public lemma increments_tail (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, jump (extra f) i = mass (best f) n := by
  have e (i : ℕ) : jump (extra f) i = mass (best f) (i+1) - mass (best f) i := by
    rw [jump,extra,Nat.cast_sub (best_step f i),mass,mass]
    push_cast
    rw [pow_succ]
    field_simp
  simp_rw [e,Finset.sum_range_sub]
  simp [mass]

public lemma vanishing_cost {d : ℕ → ℕ} {k : ℕ} {S : ℝ} (a : HasSum (jump d) S)
    (b : Summable (momentCost d k)) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)^k * (S - ∑ i ∈ Finset.range n, jump d i)) atTop (𝓝 0) := by
  let V := momentCost d k
  have t := tendsto_const_nhds (x := ∑' i, V i) |>.sub b.hasSum.tendsto_sum_nat
  change Tendsto (fun n ↦ (∑' i, V i) - ∑ i ∈ Finset.range n, V i) _ (𝓝 ((∑' i, V i) - ∑' i, V i)) at t
  rw [sub_self] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t ?_ ?_
  · intro n
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr ((a.summable.sum_le_tsum _
        (fun _ _ ↦ by unfold jump; positivity)).trans_eq a.tsum_eq))
  intro n
  refine hasSum_le ?_ (((hasSum_nat_add_iff' n).mpr a).mul_left _)
    ((hasSum_nat_add_iff' n).mpr b.hasSum)
  intro j
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (show n ≤ j+n by omega)) k) (show 0 ≤ jump d (j+n) by unfold jump; positivity)

public lemma attracting_positive : 0 < volume.real attracting := by
  have h : Interior.bulb ⊆ attracting := fun _ m ↦
    mem_iUnion.mpr ⟨2,mem_test.mpr (Interior.bulb_attracts m)⟩
  have t := measureReal_mono h (measure_ne_top_of_subset all_subset Interior.finite_M)
  rw [Interior.bulb_area] at t
  exact lt_of_lt_of_le (by positivity) t

public theorem inside_slow : ¬ Summable (momentCost gainInside 1) := by
  intro b
  have t := vanishing_cost inside_sum b
  have h := attracting_positive
  apply (show 0 < (3/4) * volume.real attracting by positivity).not_ge
  apply ge_of_tendsto t
  filter_upwards [eventually_gt_atTop 0] with n p
  rw [gainInside,increments_tail,pow_one]
  obtain ⟨j,v,e⟩ := attained (fun n ↦ (Grid.selected n).card) p
  rw [e,mass,← grid_mass_cast]
  exact Grid.inside_loss p v.le

public theorem outside_slow : ¬ Summable (momentCost gainOutside 5) := by
  intro b
  have t := vanishing_cost outside_sum b
  apply (show (0:ℝ) < 3/160000 by norm_num).not_ge
  apply ge_of_tendsto t
  filter_upwards [eventually_ge_atTop 4] with n p
  have f : (4:ℝ) ≤ n := by exact_mod_cast p
  have m : 0 < (n:ℝ) := by linarith
  rw [gainOutside,increments_tail]
  obtain ⟨j,v,e⟩ := attained (fun n ↦ (Grid.escaped n).card) (show 0 < n by omega)
  rw [e,mass,← grid_mass_cast]
  have g := Grid.outside_loss (show 0 < 1/(n:ℝ) by positivity)
    (one_div_le_one_div_of_le (by norm_num) f) (j := j) (by
      rw [← div_eq_mul_one_div,div_le_iff₀ m,one_mul]
      exact_mod_cast (show j+1 ≤ n by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (pow_nonneg m.le _))
  field_simp
  exact le_rfl

end
end MandelbrotArea.ArithmeticTerm
