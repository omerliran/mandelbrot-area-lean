module

public import MandelbrotArea.Density
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative control of nearby holes

Enlarge all open balls of radius at most one contained in S by a
factor K. The area of their union is at most 16 K² times the area of S.
This estimate can be summed over disjoint shells and dyadic scales.
-/

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def disks (S : Set ℂ) : Set (ℂ × ℝ) :=
  {a | 0 < a.2 ∧ a.2 ≤ 1 ∧ ball a.1 a.2 ⊆ S}

/-- Enlarge each disk from S separately. -/
@[expose] public def enlarge (S : Set ℂ) (K : ℝ) :=
  ⋃ a ∈ disks S, ball a.1 (K*a.2)

public lemma mem_enlarge {S : Set ℂ} {K r : ℝ} {w c : ℂ} (hr : 0 < r) (h : r ≤ 1)
    (sub : ball w r ⊆ S) (d : dist c w < K*r) : c ∈ enlarge S K :=
  mem_iUnion₂.mpr ⟨(w,r), ⟨hr,h,sub⟩, mem_ball.mpr d⟩

public lemma enlarge_open (S : Set ℂ) (K : ℝ) : IsOpen (enlarge S K) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball

public theorem enlarge_area (S : Set ℂ) {K : ℝ} (hK : 1 ≤ K) :
    volume (enlarge S K) ≤ ENNReal.ofReal ((4*K)^2) * volume S := by
  have p : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨u,sub,dis,cover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (disks S) Prod.fst (fun a ↦ K*a.2) K (fun a ha ↦ mul_le_of_le_one_right p ha.2.1)
    4 (by norm_num)
  have dis' : u.PairwiseDisjoint (fun a ↦ ball a.1 a.2) := by
    intro a ha b hb ne
    exact (dis ha hb ne).mono
      (ball_subset_ball (le_mul_of_one_le_left (sub ha).1.le hK))
      (ball_subset_ball (le_mul_of_one_le_left (sub hb).1.le hK))
  have count := dis'.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun _ ha ↦ ⟨_,mem_ball_self (sub ha).1⟩)
  have inner : (⋃ a ∈ u, ball a.1 a.2) ⊆ S :=
    iUnion₂_subset fun _ h ↦ (sub h).2.2
  have outer : enlarge S K ⊆ ⋃ a ∈ u, ball a.1 (4*(K*a.2)) := by
    apply iUnion₂_subset
    intro a ha
    obtain ⟨b,hb,h⟩ := cover a ha
    exact fun _ hz ↦ mem_iUnion₂.mpr ⟨b,hb,h hz⟩
  refine (measure_mono outer).trans ((measure_biUnion_le volume count _).trans ?_)
  refine le_trans ?_ (mul_le_mul_right (measure_mono inner) (ENNReal.ofReal ((4*K)^2)))
  rw [measure_biUnion count dis' (fun _ _ ↦ measurableSet_ball), ← ENNReal.tsum_mul_left]
  apply le_of_eq
  apply tsum_congr
  intro a
  rw [Complex.volume_ball, Complex.volume_ball, ← mul_assoc,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]

@[expose] public def scale (k : ℕ) : ℝ := 256 * 2^k

private def cost (S : Set ℂ) (k : ℕ) (c : ℂ) : ℝ≥0∞ :=
  (enlarge S (scale k)).indicator (fun _ ↦ ENNReal.ofReal ((1/8:ℝ)^k)) c

private lemma cost_measurable (S : Set ℂ) (k : ℕ) : Measurable (cost S k) :=
  measurable_const.indicator (enlarge_open _ _).measurableSet

private lemma cost_bound (S : Set ℂ) (k : ℕ) :
    ∫⁻ c, cost S k c ∂volume ≤ ENNReal.ofReal (1024^2 * (1/2:ℝ)^k) * volume S := by
  have hk : 1 ≤ scale k := by
    unfold scale
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  unfold cost
  rw [lintegral_indicator (enlarge_open _ _).measurableSet, setLIntegral_const]
  apply (mul_le_mul_right (enlarge_area S hk) _).trans
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have e : (1/8:ℝ)^k * (4 * scale k)^2 = 1024^2 * (1/2:ℝ)^k := by
    rw [scale, ← mul_assoc, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul,
      mul_left_comm, ← mul_pow]
    norm_num
  rw [e]

private lemma total_cost {S : ℕ → Set ℂ} (fin : ∑' n, volume (S n) ≠ ∞) :
    ∀ᵐ c : ℂ ∂volume, ∑' n, ∑' k, cost (S n) k c ≠ ∞ := by
  have meas (n : ℕ) : Measurable (fun c ↦ ∑' k, cost (S n) k c) :=
    Measurable.tsum (cost_measurable _)
  refine (ae_lt_top (Measurable.tsum meas) ?_).mono fun c h ↦ h.ne
  rw [lintegral_tsum (fun i ↦ (meas i).aemeasurable)]
  let A := ∑' k : ℕ, ENNReal.ofReal (1024^2 * (1/2:ℝ)^k)
  have fa : A ≠ ∞ := by
    unfold A
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_left (1024^2))]
    finiteness
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top fa fin) ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [lintegral_tsum (fun k ↦ (cost_measurable (S n) k).aemeasurable)]
  unfold A
  rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum (cost_bound _)

/-- At almost every point the relative sizes of nearby disks in a
summable family of sets can be controlled with a cube-summable loss. -/
public theorem avoid_disks {S : ℕ → Set ℂ} (fin : ∑' n, volume (S n) ≠ ∞) :
    ∀ᵐ c : ℂ ∂volume, ∃ j : ℕ → ℕ, Summable (fun n ↦ ((1/2:ℝ)^(j n))^3) ∧
      ∀ᶠ n in atTop, 0 < j n ∧ c ∉ enlarge (S n) (scale (j n)) := by
  classical
  filter_upwards [total_cost fin] with c h
  have ex (n : ℕ) : ∃ k : ℕ, c ∈ enlarge (S n) (scale k) ∨ k = n := ⟨n,Or.inr rfl⟩
  let i n := Nat.find (ex n)
  let j n := i n - 1
  have summ : Summable (fun n ↦ ((1/2:ℝ)^(j n))^3) := by
    have g := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
    refine ((g.add (ENNReal.summable_toReal h)).mul_left 8).of_nonneg_of_le
      (fun _ ↦ by positivity) ?_
    intro n
    have e : ((1/2:ℝ)^(j n))^3 ≤ 8 * (1/8:ℝ)^(i n) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
      unfold j
      cases i n with
      | zero => norm_num
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; linarith
    apply e.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases (show c ∈ enlarge (S n) (scale (i n)) ∨ i n = n from Nat.find_spec (ex n)) with hj | hj
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have le := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top h n)
        (ENNReal.le_tsum (f := fun k ↦ cost (S n) k c) (i n))
      simpa only [cost, indicator_of_mem hj, ENNReal.toReal_ofReal (by positivity :
        (0:ℝ) ≤ (1/8:ℝ)^(i n))] using le
    · simp only [hj]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine ⟨j,summ,?_⟩
  filter_upwards [summ.tendsto_atTop_zero.eventually_lt_const zero_lt_one] with n hn
  have pos : 0 < j n := by
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at hn
  refine ⟨pos,fun he ↦ Nat.find_min (ex n) (m := j n) ?_ (Or.inl he)⟩
  change j n < i n
  unfold j at *
  omega

end
end MandelbrotArea.Periods
