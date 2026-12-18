module

public import MandelbrotArea.RadialSumPrime
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact period-2 flux, period-4 incoming sum, and even-period radial identities

For the unique period-2 component (the bulb `B(-1, 1/4)`), the analytic
continuation of the inverse multiplier map is `w ↦ -1 + w / 4`. Combining
this with `sample_cancellation` yields:
- exact period-2 flux and root-of-unity quadrature `S_2(q) = π / 16` (`q > 1`),
- exact period-4 incoming velocity sum `∑_{period U = 4} rootFlux U = -π / 8`,
- the odd-prime relation `S_q(2) + 2 S_{2q}(1) = -π / (2q)`, and
- the exact power-of-two tail sum `∑_{j=2}^k 2^j S_{2^j}(2^{k-j}) = -π / 2`.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U : ↑components} {z w : ℂ} {q k : ℕ}

/-- On any point of the open unit disk whose image lies in `U`, a period-2
component's extended inverse multiplier map equals `w ↦ -1 + w / 4`. -/
private lemma period_two_at (e : period U = 2) (hw : w ∈ ball (0 : ℂ) 1)
    (hu : extended U w ∈ U.val) :
    extended U w = -1 + w / 4 := by
  have b := Collar.spec U
  have hcl : w ∈ closedBall (0 : ℂ) (1 + Collar.width U) := by
    rw [mem_closedBall_zero_iff]
    exact (mem_ball_zero_iff.mp hw).le.trans (by linarith [b.pos])
  obtain ⟨y, hy⟩ := b.equation w hcl
  simp only [e, show (2 : ℕ) - 1 = 1 from rfl, cycleSystem, orbit, Prod.mk.injEq, quad,
    mul_one] at hy
  set c := extended U w
  have hfac : (y ^ 2 + c - y) * (y ^ 2 + c + y + 1) = 0 := by
    linear_combination hy.1
  rcases mul_eq_zero.mp hfac with hfix | hsum
  · exfalso
    have hmem : c ∈ layer 2 := e ▸ period_spec U hu
    have hnot1 : c ∉ test 1 := by
      intro ht1
      exact hmem.2 (mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨by omega, ht1⟩⟩)
    apply hnot1
    refine ⟨y, ?_, ?_⟩
    · simp only [orbit, quad]
      linear_combination hfix
    · simp only [orbit, mul_one]
      have hsq : (2 * y) * (2 * y) = w := by
        have hfix' : y ^ 2 + c = y := sub_eq_zero.mp hfix
        rw [hfix'] at hy
        linear_combination hy.2
      have hnorm : ‖2 * y‖ ^ 2 < 1 := by
        rw [← norm_pow, sq, hsq]
        exact mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg (2 * y)]
  · linear_combination (1 - y) * hsum + (1 / 4 : ℂ) * hy.2

/-- The extended inverse multiplier map of a period-2 component agrees with
`w ↦ -1 + w / 4` on a neighborhood of every point of the unit circle. -/
public theorem period_two (e : period U = 2) (h : ‖z‖ = 1) :
    extended U =ᶠ[𝓝 z] (fun w : ℂ ↦ -1 + w / 4) := by
  have b := Collar.spec U
  let R := 1 + Collar.width U
  have hR : 1 < R := by linarith [b.pos]
  have han1 : AnalyticOnNhd ℂ (extended U) (ball (0 : ℂ) R) :=
    b.analytic.mono ball_subset_closedBall
  have han2 : AnalyticOnNhd ℂ (fun w : ℂ ↦ -1 + w / 4) (ball (0 : ℂ) R) :=
    analyticOnNhd_const.add (analyticOnNhd_id.div analyticOnNhd_const (fun _ _ ↦ by norm_num))
  have h0_mem : extended U 0 ∈ U.val := by
    rw [Arc.restrict U (mem_ball_self one_pos)]
    change (inverseBranch (central U)).g 0 ∈ U.val
    rw [(inverseBranch (central U)).center]
    have u := center_mem (central U)
    rwa [central_spec] at u
  have hcont0 : ContinuousAt (extended U) 0 :=
    (han1 0 (mem_ball_self (by positivity))).continuousAt
  have hev : extended U =ᶠ[𝓝 (0 : ℂ)] (fun w : ℂ ↦ -1 + w / 4) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos,
      hcont0.preimage_mem_nhds ((component_open U.property).mem_nhds h0_mem)] with w hw hu
    exact period_two_at e hw hu
  have heq : EqOn (extended U) (fun w : ℂ ↦ -1 + w / 4) (ball (0 : ℂ) R) :=
    han1.eqOn_of_preconnected_of_eventuallyEq han2 (convex_ball (0 : ℂ) R).isPreconnected
      (mem_ball_self (by positivity)) hev
  have hz : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, h]
    exact hR
  filter_upwards [isOpen_ball.eventually_mem hz] with w hw
  exact heq hw

/-- Exact boundary flux on the period-2 bulb: `flux (extended U) z = (π / 16) * (1 - 4z)`. -/
public theorem period_two_flux (e : period U = 2) (h : ‖z‖ = 1) :
    flux (extended U) z = ((π : ℂ) / 16) * (1 - 4 * z) := by
  have d : HasDerivAt (fun w : ℂ ↦ -1 + w / 4) (1 / 4) z := by
    refine ((hasDerivAt_const z (-1 : ℂ)).add ((hasDerivAt_id' z).div_const 4)).congr_deriv ?_
    ring
  have p : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    simp
  rw [flux, (period_two e h).deriv_eq, d.deriv, (period_two e h).eq_of_nhds]
  simp only [map_add, map_neg, map_one, map_div₀, map_ofNat]
  linear_combination ((π : ℂ) / 16) * p

/-- For every `q > 1`, the period-2 root-of-unity quadrature equals `π / 16`. -/
public theorem sample_two (e : period U = 2) (h : 1 < q) :
    sample U q = (π : ℂ) / 16 := by
  have p := zero_lt_one.trans h
  have u : (q : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [exact_sample U p, average]
  simp_rw [fun k ↦ period_two_flux e (unit p k)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, rotor_sum h,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- The summed period-2 quadrature block equals `π / 16` for every `q > 1`. -/
public lemma block_two (h : 1 < q) :
    (∑ U ∈ Collar.block 2, sample U q) = (π : ℂ) / 16 := by
  have b : (∑ U ∈ Collar.block 2, sample U q) =
      ∑ U ∈ Collar.block 2, (volume.real U.val : ℂ) := by
    refine Finset.sum_congr rfl fun U u ↦ ?_
    apply tendsto_nhds_unique _ (sample_limit U)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 1] with n l
    exact (sample_two (Collar.mem_block.mp u) h).trans
      (sample_two (Collar.mem_block.mp u) l).symm
  rw [b, ← Complex.ofReal_sum, ← Collar.area_block, area, layer_two, Interior.bulb_area]
  push_cast
  rfl

/-- Exact period-4 incoming velocity sum: `∑_{period U = 4} rootFlux U = -π / 8`. -/
public theorem rootFlux_four :
    (∑ U ∈ Collar.block 4, rootFlux U) = -((π : ℂ) / 8) := by
  have t := sample_cancellation (show 0 < 4 by decide)
  have hdiv : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hdiv] at t
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Nat.div_one, show (4 : ℕ) / 2 = 2 from rfl, Nat.div_self (show 0 < 4 by decide),
    Nat.cast_one, one_mul, Nat.cast_ofNat] at t
  rw [block_one (by decide), block_two (by decide)] at t
  simp_rw [sample_one] at t
  linear_combination (1 / 4 : ℂ) * t

/-- For every odd prime `q`, `S_q(2) + 2 S_{2q}(1) = -π / (2q)`. -/
public theorem twice_prime (hq : q.Prime) (h2 : q ≠ 2) :
    (∑ U ∈ Collar.block q, sample U 2) + 2 * (∑ U ∈ Collar.block (2 * q), rootFlux U) =
      -((π : ℂ) / (2 * (q : ℂ))) := by
  have hpos : 0 < 2 * q := Nat.mul_pos (by decide) hq.pos
  have hdiv : Nat.divisors (2 * q) = {1, 2, q, 2 * q} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, hpos.ne', ne_eq,
      not_false_eq_true, and_true]
    constructor
    · intro hd
      by_cases h2d : 2 ∣ d
      · obtain ⟨m, rfl⟩ := h2d
        have hmq : m ∣ q := (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hd
        rcases hq.eq_one_or_self_of_dvd m hmq with hm | hm
        · rw [hm]; exact Or.inr (Or.inl rfl)
        · rw [hm]; exact Or.inr (Or.inr (Or.inr rfl))
      · have hdq : d ∣ q := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.dvd_of_dvd_mul_left hd
        rcases hq.eq_one_or_self_of_dvd d hdq with hd1 | hdq'
        · exact Or.inl hd1
        · exact Or.inr (Or.inr (Or.inl hdq'))
    · rintro (hd | hd | hd | hd)
      · rw [hd]; exact one_dvd _
      · rw [hd]; exact dvd_mul_right 2 q
      · rw [hd]; exact dvd_mul_left q 2
      · rw [hd]
  have hq1 : q ≠ 1 := hq.ne_one
  have h2q1 : 2 * q ≠ 1 := by omega
  have h2q2 : 2 * q ≠ 2 := by omega
  have h2qq : 2 * q ≠ q := by have := hq.pos; omega
  have t := sample_cancellation hpos
  rw [hdiv] at t
  rw [Finset.sum_insert (by simp [hq1.symm, h2q1.symm]),
      Finset.sum_insert (by simp [h2.symm, h2q2.symm]),
      Finset.sum_insert (by simp [h2qq.symm]),
      Finset.sum_singleton] at t
  have hd1 : 2 * q / 1 = 2 * q := Nat.div_one _
  have hd2 : 2 * q / 2 = q := Nat.mul_div_cancel_left q (by decide)
  have hdq : 2 * q / q = 2 := Nat.mul_div_cancel 2 hq.pos
  have hd2q : 2 * q / (2 * q) = 1 := Nat.div_self hpos
  rw [hd1, hd2, hdq, hd2q, Nat.cast_one, one_mul, block_one (by have := hq.two_le; omega),
      block_two hq.one_lt] at t
  simp_rw [sample_one] at t
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  push_cast at t
  field_simp [hq0]
  linear_combination 2 * t

/-- For every `k ≥ 2`, the power-of-two tail sum from period `4` to `2^k` equals `-π / 2`. -/
public theorem two_pow (hk : 2 ≤ k) :
    (∑ j ∈ Finset.Icc 2 k,
        ((2 ^ j : ℕ) : ℂ) * ∑ U ∈ Collar.block (2 ^ j), sample U (2 ^ (k - j))) =
      -((π : ℂ) / 2) := by
  have hpos : 0 < 2 ^ k := by positivity
  have t := sample_cancellation hpos
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map] at t
  simp only [Function.Embedding.coeFn_mk] at t
  have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at t
  have hdiv1 : 2 ^ k / 2 = 2 ^ (k - 1) := by
    simpa only [pow_one] using Nat.pow_div (x := 2) (by omega : 1 ≤ k) (by decide : 0 < 2)
  have h1lt : 1 < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have h1lt' : 1 < 2 ^ (k - 1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [pow_zero, pow_one, Nat.div_one, hdiv1, Nat.cast_one, one_mul, block_one h1lt,
      block_two h1lt'] at t
  have hcongr : (∑ j ∈ Finset.Icc 2 k,
      ((2 ^ j : ℕ) : ℂ) * ∑ U ∈ Collar.block (2 ^ j), sample U (2 ^ k / 2 ^ j)) =
      ∑ j ∈ Finset.Icc 2 k,
      ((2 ^ j : ℕ) : ℂ) * ∑ U ∈ Collar.block (2 ^ j), sample U (2 ^ (k - j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.pow_div (Finset.mem_Icc.mp hj).2 (by decide)]
  rw [hcongr] at t
  push_cast at t ⊢
  linear_combination t

end
end MandelbrotArea.Periods.RadialSum
