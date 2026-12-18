module

public import MandelbrotArea.Shells
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stretched exponential estimate for parameter derivatives

The positive part of the logarithm of the derivative norm, cubed and
divided by n², tends to zero. This applies at every fixed order, on a
single full-measure subset of M.
-/

open Filter Set Metric MeasureTheory Finset
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

private lemma cube_sum (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    (∑ i ∈ range n, a i)^3 ≤ (n:ℝ)^2 * ∑ i ∈ range n, a i^3 := by
  rcases n.eq_zero_or_pos with e | pos
  · simp [e]
  let S := ∑ i ∈ range n, a i
  have hs : 0 ≤ S := sum_nonneg fun i _ ↦ ha _
  have h (i : ℕ) : 3 * S^2 * ((n:ℝ) * a i) ≤ (n:ℝ)^3 * a i^3 + 2*S^3 := by
    linarith only [mul_nonneg (sq_nonneg ((n:ℝ)*a i-S))
      (show 0 ≤ (n:ℝ)*a i+2*S by have := ha i; positivity)]
  have b := sum_le_sum (s := range n) (fun i _ ↦ h i)
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at b
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n)
  unfold S at b
  linarith only [b]

private lemma cube_tail {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (sm : Summable (fun i ↦ a i ^ 3)) (m n : ℕ) (hm : m ≤ n) :
    (∑ i ∈ range n, a i)^3 ≤ 4*(∑ i ∈ range m, a i)^3 +
      4*(n:ℝ)^2 * ∑' i, a (i+m)^3 := by
  let P := ∑ i ∈ range m, a i
  let T := ∑ i ∈ range (n-m), a (i+m)
  have hp : 0 ≤ P := sum_nonneg fun i _ ↦ ha _
  have ht : 0 ≤ T := sum_nonneg fun i _ ↦ ha _
  have e : (∑ i ∈ range n, a i) = P+T := by
    have h := sum_range_add a m (n-m)
    rw [Nat.add_sub_of_le hm] at h
    simpa only [P,T, Nat.add_comm m] using h
  have le : T^3 ≤ (n:ℝ)^2 * ∑' i, a (i+m)^3 := by
    apply (cube_sum (fun i ↦ a (i+m)) (fun _ ↦ ha _) (n-m)).trans
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (Nat.sub_le n m)) _)
      (((summable_nat_add_iff m).mpr sm).sum_le_tsum _
        (fun i _ ↦ pow_nonneg (ha _) _))
      (sum_nonneg fun _ _ ↦ pow_nonneg (ha _) _) (sq_nonneg _)
  rw [e]
  change (P+T)^3 ≤ 4*P^3 + _
  linarith only [le, mul_nonneg (sq_nonneg (P-T)) (add_nonneg hp ht)]

private lemma cube_average {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (sm : Summable (fun i ↦ a i ^ 3)) :
    Tendsto (fun n ↦ (∑ i ∈ range n, a i)^3 / (n:ℝ)^2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨m,hm⟩ := ((tendsto_sum_nat_add (fun i ↦ a i^3)).eventually_lt_const
    (show 0 < ε/8 by positivity)).exists
  have lim : Tendsto (fun n : ℕ ↦ 4*(∑ i ∈ range m, a i)^3 / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simp only [sq]
      exact tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually_lt_const (show 0 < ε/2 by positivity),
    eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hmn hn0
  have p : 0 < (n:ℝ)^2 := by positivity
  have pos : 0 ≤ ∑ i ∈ range n, a i := sum_nonneg fun _ _ ↦ ha _
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ p]
  rw [div_lt_iff₀ p] at hn
  linarith only [cube_tail ha sm m n hmn, hn, mul_lt_mul_of_pos_left hm p]

private lemma radius_log {δ : ℝ} (hδ : 0 < δ) {d : ℕ → ℝ}
    (hd : ∀ i, d i ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    Real.log δ - 2*(∑ i ∈ range n, d i) ≤ Real.log (radius δ d n) := by
  have p (i : ℕ) : 0 < 1-d i := by linarith [(hd i).2]
  have ineq (i : ℕ) : -(Real.log (1-d i)) ≤ 2*d i := by
    rw [← Real.log_inv]
    apply (Real.log_le_sub_one_of_pos (inv_pos.mpr (p i))).trans
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (p i)]
    nlinarith [mul_nonneg (hd i).1 (sub_nonneg.mpr (hd i).2)]
  have h := sum_le_sum (s := range n) (fun i _ ↦ ineq i)
  rw [sum_neg_distrib, ← mul_sum] at h
  rw [radius, Real.log_mul hδ.ne' (prod_pos (fun i _ ↦ p i)).ne',
    Real.log_prod (fun i _ ↦ (p i).ne')]
  linarith

private lemma estimate {c : ℂ} {δ : ℝ} (hδ : 0 < δ) {d : ℕ → ℝ}
    (hd : ∀ i, d i ∈ Icc (0:ℝ) (1/2))
    (b : ∀ n, ∀ w ∈ closedBall c (radius δ d n), ‖critical n w‖ ≤ 3)
    (k n : ℕ) :
    Real.log (max 1 ‖iteratedDeriv k (critical n) c‖) ≤
      |Real.log ((k.factorial:ℝ)*3) - k * Real.log δ| + 2*k*(∑ i ∈ range n, d i) := by
  have p := (radius_bounds hδ hd n).1
  have nonneg : 0 ≤ ∑ i ∈ range n, d i := sum_nonneg fun i _ ↦ (hd i).1
  rcases le_total ‖iteratedDeriv k (critical n) c‖ 1 with le | le
  · rw [max_eq_left le, Real.log_one]
    positivity
  rw [max_eq_right le]
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := c) (C := 3) k p (critical_entire n).diffContOnCl
    (fun z hz ↦ b n z (sphere_subset_closedBall hz))
  apply (Real.log_le_log (zero_lt_one.trans_le le) h).trans
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  linarith only [le_abs_self (Real.log ((k.factorial:ℝ)*3) - k*Real.log δ),
    mul_le_mul_of_nonneg_left (radius_log hδ hd n) (Nat.cast_nonneg (α := ℝ) k)]

/-- A quantitative alternative to merely subexponential growth. -/
@[expose] public def SlowRate (c : ℂ) : Prop :=
  ∀ k : ℕ, Tendsto (fun n : ℕ ↦
    (Real.log (max 1 ‖iteratedDeriv k (critical n) c‖))^3 / (n:ℝ)^2) atTop (𝓝 0)

public theorem slowRate_of_controlled {c : ℂ} (h : Controlled c) : SlowRate c := by
  obtain ⟨δ,d,hδ,hd,sm,b⟩ := h
  intro k
  let C := |Real.log ((k.factorial:ℝ)*3) - k*Real.log δ|
  have hc : 0 ≤ C := abs_nonneg _
  have lim : Tendsto (fun n : ℕ ↦ 4*C^3/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simp only [sq]
      exact tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop)
  have a := (cube_average (fun i ↦ (hd i).1) sm).const_mul (4*(2*(k:ℝ))^3)
  rw [mul_zero] at a
  have u := lim.add a
  rw [add_zero] at u
  have hp (n) : 0 ≤ Real.log (max 1 ‖iteratedDeriv k (critical n) c‖) :=
    Real.log_nonneg (le_max_left _ _)
  refine squeeze_zero (fun n ↦ div_nonneg (pow_nonneg (hp n) 3) (sq_nonneg _)) ?_ u
  intro n
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (pow_le_pow_left₀ (hp n) (estimate hδ hd b k n) 3).trans
  let D := 2*(k:ℝ)*(∑ i ∈ range n, d i)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ (hd i).1)
  have t := mul_nonneg (sq_nonneg (C-D)) (add_nonneg hc hD)
  unfold C D at t
  unfold C
  linarith only [t]

/-- On a single full-area subset of M, for every fixed derivative
order the logarithm of the norm grows as o(n^(2/3)). -/
public theorem rate_ae : ∀ᵐ c : ℂ ∂volume, c ∈ M → SlowRate c := by
  filter_upwards [controlled_ae] with c h hc using slowRate_of_controlled (h hc)

end
end MandelbrotArea.Periods
