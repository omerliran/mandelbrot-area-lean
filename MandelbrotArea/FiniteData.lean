module

public import MandelbrotArea.Factorial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite spectral data do not determine the total in the class of Lambert sums

The added summand doubles a single period weight. This does not represent
a second Mandelbrot set. The result isolates the need for information
specific to the dynamics if one wants to determine the missing moment.
-/

open Filter Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def perturbed (q : ℕ) (z : ℂ) := B z + piece q z

@[expose] public def perturbedLimit (q : ℕ) (w : ℂ) :=
  limUnder (𝓝[<] (1:ℝ)) (fun r ↦ ((1-r:ℝ):ℂ) * perturbed q (r*w))

@[expose] public def perturbedMoment (q n : ℕ) : ℂ :=
  ∑' w : {z : ℂ | ‖z‖ = 1}, w.val^n * perturbedLimit q w

public lemma perturbed_limit (q : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    perturbedLimit q w = scaledRadial w + -2 * (share q w : ℂ) := by
  rw [scaledRadial_eq hw]
  have h := (radial_limit hw).add (radial_one q w)
  simp only [perturbedLimit,perturbed,mul_add]
  exact h.limUnder_eq

private lemma mode_support (n q : ℕ) :
    Function.support (mode n q) ⊆ {z | ‖z‖ = 1} := by
  intro w hw
  by_cases h : w^q = -1
  · have t := congrArg norm h
    rw [norm_pow,norm_neg,norm_one] at t
    exact (pow_left_inj₀ (norm_nonneg w) zero_le_one (order_pos h).ne').mp
      (t.trans (one_pow _).symm)
  · exact False.elim (hw (by simp [mode,share,h]))

public lemma perturbed_moment (q n : ℕ) :
    perturbedMoment q n = moment n + -2 * (signedArea n q : ℂ) := by
  have row : Summable (mode n q) := (mode_summable n).prod_factor q
  have sub : Summable (fun w : {z : ℂ | ‖z‖ = 1} ↦ -2 * mode n q w) :=
    (row.subtype (fun z ↦ ‖z‖ = 1)).mul_left (-2)
  rw [← single_row, ← tsum_subtype_eq_of_support_subset (mode_support n q),
    ← tsum_mul_left, moment, ← (moment_summable n).tsum_add sub]
  apply tsum_congr
  intro w
  rw [perturbed_limit q w.property,mode]
  ring

private lemma avoid (w : ℂ) : ∀ᶠ j : ℕ in atTop, w^j.factorial ≠ -1 := by
  by_cases h : ∃ m : ℕ, w^m = -1
  · obtain ⟨m,hm⟩ := h
    have p := order_pos hm
    filter_upwards [eventually_ge_atTop (m*2)] with j hj
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (by omega : 0 < m*2) hj
    rw [hk,pow_mul,pow_mul,hm]
    norm_num
  · push Not at h
    exact Eventually.of_forall fun _ ↦ h _

/-- There is such a perturbation for every finite set of sampled radial
directions and every prescribed finite list of positive frequencies.
The change in the total can be made arbitrarily small and nonzero. -/
public theorem finite_data (F : Finset ℂ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ q > N, 0 < area q ∧ area q < ε ∧
      (∀ w ∈ F, ‖w‖ = 1 → perturbedLimit q w = scaledRadial w) ∧
      (∀ n, 0 < n → n ≤ N → perturbedMoment q n = moment n) ∧
      perturbedMoment q 0 = moment 0 - 2 * (area q : ℂ) := by
  have f : ∀ᶠ j : ℕ in atTop, ∀ w ∈ F, w^j.factorial ≠ -1 :=
    (eventually_all_finset F).mpr fun w _ ↦ avoid w
  have g : ∀ᶠ j : ℕ in atTop, N < j.factorial ∧ area j.factorial < ε := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp (area_sum.tendsto_atTop_zero.eventually_lt_const he)
    filter_upwards [eventually_gt_atTop N,eventually_ge_atTop b] with j hj hj'
    exact ⟨hj.trans_le (Nat.self_le_factorial j),hb _ (hj'.trans (Nat.self_le_factorial j))⟩
  obtain ⟨j,hj,lt,small⟩ := (f.and g).exists
  refine ⟨j.factorial,lt,layer_pos (Nat.factorial_pos j),small,?_,?_,?_⟩
  · intro w hw hu
    simp [perturbed_limit _ hu,share,hj w hw]
  · intro n hp hn
    have nd : ¬ j.factorial ∣ n := fun h ↦ (hn.trans_lt lt).not_ge (Nat.le_of_dvd hp h)
    simp [perturbed_moment,signedArea,nd]
  · simp [perturbed_moment,signedArea,sub_eq_add_neg]

end
end MandelbrotArea.Periods
