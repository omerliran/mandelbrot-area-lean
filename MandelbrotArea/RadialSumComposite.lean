module

public import MandelbrotArea.RadialSumEven
public import MandelbrotArea.RadialSumDivergence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Composite-period radial-sum recurrences and holomorphic velocity moments

Building on RadialSumPairing, RadialSumPrime, RadialSumDivergence, and
RadialSumEven, this module establishes:
- general divisor-sum and proper-divisor recurrence identities for shell n 1,
- general even-period (2 ∣ n, 2 < n), prime-power (p^k), prime-square
  (p^2), and squarefree semiprime (p * q) closed-form shell identities,
- the finite hyperbolic-weighted cancellation law for arbitrary weights a, and
- exact incoming parabolic velocity sums and holomorphic moments
  ∑_{period U = p} velocity U 1 * (extended U 1)^k, including vanishing for
  every prime p > 2k + 2 and exact nonzero values at periods 2, 3, 4.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U : ↑components} {z w : ℂ} {n p q k m : ℕ}

/-- Divisor cancellation restated in terms of shell. -/
public theorem shell_cancellation (h : 0 < n) :
    ∑ d ∈ n.divisors, (d : ℂ) * shell d (n / d) = 0 :=
  sample_cancellation h

/-- The period-1 (cardioid) shell equals 3π / 8 for every q > 1. -/
public lemma shell_one_cardioid (h : 1 < q) :
    shell 1 q = 3 * (π : ℂ) / 8 :=
  block_one h

/-- The period-2 (bulb) shell equals π / 16 for every q > 1. -/
public lemma shell_two_bulb (h : 1 < q) :
    shell 2 q = (π : ℂ) / 16 :=
  block_two h

/-- For every n > 1, the weighted divisor sum over all divisors d > 1 equals -3π / 8. -/
public theorem divisors_tail (hn : 1 < n) :
    ∑ d ∈ n.divisors.erase 1, (d : ℂ) * shell d (n / d) = -(3 * (π : ℂ) / 8) := by
  have hpos : 0 < n := zero_lt_one.trans hn
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hpos.ne'⟩
  have t := shell_cancellation hpos
  rw [← Finset.add_sum_erase _ _ hmem, Nat.cast_one, one_mul, Nat.div_one,
    shell_one_cardioid hn] at t
  linear_combination t

/-- General composite recurrence expressing the incoming parabolic flux shell n 1
in terms of proper-divisor shells shell d (n / d) (1 < d ∣ n). -/
public theorem shell_one_recurrence (hn : 1 < n) :
    shell n 1 =
      -(3 * (π : ℂ) / 8) / (n : ℂ) -
        (∑ d ∈ n.properDivisors.erase 1, (d : ℂ) * shell d (n / d)) / (n : ℂ) := by
  have hpos : 0 < n := zero_lt_one.trans hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsplit : n.divisors.erase 1 = insert n (n.properDivisors.erase 1) := by
    ext d
    simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors,
      hpos.ne', ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hd1, hdn⟩
      rcases lt_or_eq_of_le (Nat.le_of_dvd hpos hdn) with hlt | rfl
      · exact Or.inr ⟨hd1, hdn, hlt⟩
      · exact Or.inl rfl
    · rintro (h | ⟨hd1, hdn, _⟩)
      · rw [h]; exact ⟨hn.ne', dvd_refl n⟩
      · exact ⟨hd1, hdn⟩
  have hnotmem : n ∉ n.properDivisors.erase 1 := by
    simp [Nat.mem_properDivisors]
  have t := divisors_tail hn
  rw [hsplit, Finset.sum_insert hnotmem, Nat.div_self hpos] at t
  apply mul_left_cancel₀ hn0
  have hrhs : (n : ℂ) *
      (-(3 * (π : ℂ) / 8) / (n : ℂ) -
        (∑ d ∈ n.properDivisors.erase 1, (d : ℂ) * shell d (n / d)) / (n : ℂ)) =
      -(3 * (π : ℂ) / 8) - ∑ d ∈ n.properDivisors.erase 1, (d : ℂ) * shell d (n / d) := by
    field_simp [hn0]
  rw [hrhs]
  linear_combination t

/-- For every even n > 2, the weighted divisor sum over all divisors d > 2 equals -π / 2. -/
public theorem even_tail (hn : 2 < n) (he : 2 ∣ n) :
    ∑ d ∈ (n.divisors.erase 1).erase 2, (d : ℂ) * shell d (n / d) = -((π : ℂ) / 2) := by
  have hpos : 0 < n := by omega
  have h1 : 1 < n := by omega
  have h2mem : 2 ∈ n.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_divisors.mpr ⟨he, hpos.ne'⟩⟩
  have hhalf : 1 < n / 2 := by omega
  have t := divisors_tail h1
  rw [← Finset.add_sum_erase _ _ h2mem, Nat.cast_ofNat, shell_two_bulb hhalf] at t
  linear_combination t

/-- For every prime p and k ≥ 1, the prime-power tail sum equals -3π / 8. -/
public theorem prime_pow_tail (hp : p.Prime) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, ((p ^ j : ℕ) : ℂ) * shell (p ^ j) (p ^ (k - j)) =
      -(3 * (π : ℂ) / 8) := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have h1lt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have t := shell_cancellation hpos
  rw [Nat.divisors_prime_pow hp, Finset.sum_map] at t
  simp only [Function.Embedding.coeFn_mk] at t
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, Nat.cast_one, one_mul, Nat.div_one,
    shell_one_cardioid h1lt] at t
  have hcongr :
      (∑ j ∈ Finset.Icc 1 k, ((p ^ j : ℕ) : ℂ) * shell (p ^ j) (p ^ k / p ^ j)) =
      ∑ j ∈ Finset.Icc 1 k, ((p ^ j : ℕ) : ℂ) * shell (p ^ j) (p ^ (k - j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.pow_div (Finset.mem_Icc.mp hj).2 hp.pos]
  rw [hcongr] at t
  linear_combination t

/-- Exact incoming parabolic flux identity for every prime square p^2. -/
public theorem prime_sq (hp : p.Prime) :
    shell (p ^ 2) 1 = -(3 * (π : ℂ) / 8) / (p : ℂ) ^ 2 - shell p p / (p : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have t := prime_pow_tail hp (by decide : 1 ≤ 2)
  have hicc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hicc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at t
  simp only [pow_one, Nat.sub_self, pow_zero, show (2 : ℕ) - 1 = 1 from rfl,
    Nat.cast_pow] at t
  apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
  have hrhs : (p : ℂ) ^ 2 * (-(3 * (π : ℂ) / 8) / (p : ℂ) ^ 2 - shell p p / (p : ℂ)) =
      -(3 * (π : ℂ) / 8) - (p : ℂ) * shell p p := by
    field_simp [hp0]
  rw [hrhs]
  linear_combination t

/-- Exact incoming parabolic flux identity for every squarefree semiprime p * q. -/
public theorem semiprime (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    shell (p * q) 1 =
      -(3 * (π : ℂ) / 8) / ((p : ℂ) * q) - shell p q / (q : ℂ) - shell q p / (p : ℂ) := by
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hdiv : Nat.divisors (p * q) = {1, p, q, p * q} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, hpos.ne', ne_eq,
      not_false_eq_true, and_true]
    constructor
    · intro hd
      by_cases hpd : p ∣ d
      · obtain ⟨m, rfl⟩ := hpd
        have hmq : m ∣ q := (mul_dvd_mul_iff_left hp.ne_zero).mp hd
        rcases hq.eq_one_or_self_of_dvd m hmq with hm | hm
        · rw [hm, mul_one]; exact Or.inr (Or.inl rfl)
        · rw [hm]; exact Or.inr (Or.inr (Or.inr rfl))
      · have hdq : d ∣ q := (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
        rcases hq.eq_one_or_self_of_dvd d hdq with hd1 | hdq'
        · exact Or.inl hd1
        · exact Or.inr (Or.inr (Or.inl hdq'))
    · rintro (hd | hd | hd | hd)
      · rw [hd]; exact one_dvd _
      · rw [hd]; exact dvd_mul_right p q
      · rw [hd]; exact dvd_mul_left q p
      · rw [hd]
  have hp1 : p ≠ 1 := hp.ne_one
  have hq1 : q ≠ 1 := hq.ne_one
  have hpq1 : p * q ≠ 1 := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have hpqp : p * q ≠ p := by
    have := hp.pos; have := hq.two_le; nlinarith
  have hpqq : p * q ≠ q := by
    have := hp.two_le; have := hq.pos; nlinarith
  have t := shell_cancellation hpos
  rw [hdiv,
    Finset.sum_insert (by simp [hp1.symm, hq1.symm, hpq1.symm]),
    Finset.sum_insert (by simp [hne, hpqp.symm]),
    Finset.sum_insert (by simp [hpqq.symm]),
    Finset.sum_singleton] at t
  rw [Nat.div_one, Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos,
    Nat.div_self hpos, Nat.cast_one, one_mul,
    shell_one_cardioid (by have := hp.two_le; have := hq.two_le; nlinarith)] at t
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  push_cast at t
  apply mul_left_cancel₀ (mul_ne_zero hp0 hq0)
  have hrhs : ((p : ℂ) * q) *
      (-(3 * (π : ℂ) / 8) / ((p : ℂ) * q) - shell p q / (q : ℂ) - shell q p / (p : ℂ)) =
      -(3 * (π : ℂ) / 8) - (p : ℂ) * shell p q - (q : ℂ) * shell q p := by
    field_simp [hp0, hq0]
  rw [hrhs]
  linear_combination t

/-- Hyperbolic-weighted cancellation law: for any weight sequence a : ℕ → ℂ and
any cutoff N, summing a (p * q) * p * shell p q over 1 ≤ p * q ≤ N gives 0. -/
public theorem weighted_cancellation (a : ℕ → ℂ) (N : ℕ) :
    ∑ p ∈ Finset.Icc 1 N, (p : ℂ) * ∑ q ∈ Finset.Icc 1 (N / p), a (p * q) * shell p q = 0 := by
  have hzero :
      (∑ n ∈ Finset.Icc 1 N, a n * ∑ d ∈ n.divisors, (d : ℂ) * shell d (n / d)) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [shell_cancellation (Finset.mem_Icc.mp hn).1, mul_zero]
  rw [← hzero]
  simp_rw [Finset.mul_sum]
  rw [show (∑ x ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 (N / x), (x : ℂ) * (a (x * i) * shell x i)) =
        ∑ x ∈ (Finset.Icc 1 N).sigma (fun x ↦ Finset.Icc 1 (N / x)),
          (x.1 : ℂ) * (a (x.1 * x.2) * shell x.1 x.2) from
        (Finset.sum_sigma (Finset.Icc 1 N) (fun x ↦ Finset.Icc 1 (N / x))
          (fun x : Σ _ : ℕ, ℕ ↦ (x.1 : ℂ) * (a (x.1 * x.2) * shell x.1 x.2))).symm,
      show (∑ x ∈ Finset.Icc 1 N, ∑ i ∈ x.divisors, a x * ((i : ℂ) * shell i (x / i))) =
        ∑ x ∈ (Finset.Icc 1 N).sigma (fun x ↦ x.divisors),
          a x.1 * ((x.2 : ℂ) * shell x.2 (x.1 / x.2)) from
        (Finset.sum_sigma (Finset.Icc 1 N) (fun x ↦ x.divisors)
          (fun x : Σ _ : ℕ, ℕ ↦ a x.1 * ((x.2 : ℂ) * shell x.2 (x.1 / x.2)))).symm]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
    have hp : 0 < p := hx.1.1
    have hq : 0 < q := hx.2.1
    have hpq : p * q ≤ N := by
      have := (Nat.le_div_iff_mul_le hp).mp hx.2.2
      rwa [mul_comm] at this
    exact ⟨⟨Nat.mul_pos hp hq, hpq⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right p q, (Nat.mul_pos hp hq).ne'⟩⟩
  · rintro ⟨p₁, q₁⟩ hx₁ ⟨p₂, q₂⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hmul, rfl⟩
    have hq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left hx₁.1.1 hmul
    subst hq
    rfl
  · rintro ⟨n, d⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy
    have hn : 0 < n := hy.1.1
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hy.2.1 hn
    have hdn : d ≤ n := Nat.le_of_dvd hn hy.2.1
    have hqpos : 0 < n / d := Nat.div_pos hdn hd
    have hqle : n / d ≤ N / d := Nat.div_le_div_right hy.1.2
    refine ⟨⟨d, n / d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hd, hdn.trans hy.1.2⟩, ⟨hqpos, hqle⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact Nat.mul_div_cancel' hy.2.1
  · rintro ⟨p, q⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    rw [Nat.mul_div_cancel_left q hx.1.1]
    ring

/-! ### Exact incoming parabolic velocities and holomorphic moments -/

/-- Exact velocity formula on the period-1 cardioid boundary. -/
public theorem cardioid_velocity (e : period U = 1) (h : ‖z‖ = 1) :
    velocity U z = z * (1 / 2 - z / 2) := by
  have d : HasDerivAt Interior.parameter (1 / 2 - z / 2) z := by
    refine (((hasDerivAt_id' z).div_const 2).fun_sub
      ((hasDerivAt_pow 2 z).div_const 4)).congr_deriv ?_
    push_cast
    ring
  rw [velocity, e, Nat.cast_one, one_pow, one_mul, (cardioid e h).deriv_eq, d.deriv]

/-- Exact velocity formula on the period-2 bulb boundary: velocity U z = z. -/
public theorem period_two_velocity (e : period U = 2) (h : ‖z‖ = 1) :
    velocity U z = z := by
  have d : HasDerivAt (fun w : ℂ ↦ -1 + w / 4) (1 / 4) z := by
    refine ((hasDerivAt_const z (-1 : ℂ)).add ((hasDerivAt_id' z).div_const 4)).congr_deriv ?_
    ring
  rw [velocity, e, Nat.cast_ofNat, (period_two e h).deriv_eq, d.deriv]
  ring

/-- The sum of w^m over all q-th roots of unity vanishes for 0 < m < q. -/
public lemma nthRoots_pow_sum (hq : 0 < q) (hm0 : 0 < m) (hmq : m < q) :
    (∑ w ∈ nthRootsFinset q (1 : ℂ), w ^ m) = 0 := by
  have havg := roots hq (fun w : ℂ ↦ w ^ m)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  suffices h0 : (∑ k ∈ Finset.range q, (rotor q ^ k) ^ m) = 0 by
    unfold average at havg
    rw [h0, zero_div] at havg
    exact (div_eq_zero_iff.mp havg.symm).resolve_right hq0
  have hne : rotor q ^ m ≠ 1 := by
    intro h1
    have hdvd : q ∣ m := (primitive hq).dvd_of_pow_eq_one m h1
    exact (Nat.le_of_dvd hm0 hdvd).not_gt hmq
  have hpow : (rotor q ^ m) ^ q = 1 := by
    rw [pow_right_comm, (primitive hq).pow_eq_one, one_pow]
  have hcongr : (∑ k ∈ Finset.range q, (rotor q ^ k) ^ m) =
      ∑ k ∈ Finset.range q, (rotor q ^ m) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hcongr, geom_sum_eq hne, hpow, sub_self, zero_div]

private lemma nthRoots_const_sum (hq : 0 < q) (c : ℂ) :
    (∑ _w ∈ nthRootsFinset q (1 : ℂ), c) = (q : ℂ) * c := by
  have havg := roots hq (fun _ : ℂ ↦ c)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold average at havg
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ c hq0] at havg
  exact (div_eq_iff hq0).mp havg.symm |>.trans (mul_comm _ _)

private lemma cardioid_block_eq (f : ℂ → ℂ) (hq : 0 < q) :
    (∑ U ∈ Collar.block 1, ∑ w ∈ nthRootsFinset q (1 : ℂ),
        velocity U w * f (extended U w)) =
      ∑ w ∈ nthRootsFinset q (1 : ℂ),
        (w * (1 / 2 - w / 2)) * f (Interior.parameter w) := by
  have hcard : (Collar.block 1).card = 1 := by
    by_contra hne
    have harea := Collar.area_block 1
    rw [area, layer_one, Interior.cardioid_area] at harea
    have hpos : 0 < (Collar.block 1).card := by
      rw [Finset.card_pos]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at harea
      linarith [Real.pi_pos]
    have hge2 : 2 ≤ (Collar.block 1).card := by omega
    have hsum : ∑ U ∈ Collar.block 1, volume.real U.val =
        ((Collar.block 1).card : ℝ) * (3 * π / 8) := by
      have heach : ∀ U ∈ Collar.block 1, volume.real U.val = 3 * π / 8 := by
        intro U hU
        have hlim : Tendsto (sample U) atTop (𝓝 (volume.real U.val : ℂ)) := sample_limit U
        have hconst : Tendsto (sample U) atTop (𝓝 (3 * (π : ℂ) / 8)) := by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_gt_atTop 1] with n hn
          exact (sample_cardioid (Collar.mem_block.mp hU) hn).symm
        have heq := tendsto_nhds_unique hlim hconst
        exact_mod_cast heq
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at harea
    have h2 : (2 : ℝ) ≤ ((Collar.block 1).card : ℝ) := by exact_mod_cast hge2
    nlinarith [Real.pi_pos]
  obtain ⟨U₁, hU₁⟩ := Finset.card_eq_one.mp hcard
  have hp1 : period U₁ = 1 := Collar.mem_block.mp (by rw [hU₁]; exact Finset.mem_singleton_self U₁)
  rw [hU₁, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 : ‖w‖ = 1 := by
    have hpow := (mem_nthRootsFinset hq (1 : ℂ)).mp hw
    have hnorm : ‖w‖ ^ q = 1 := by rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hq.ne').mp hnorm
  rw [cardioid_velocity hp1 hw1, (cardioid hp1 hw1).eq_of_nhds]

private lemma bulb_block_eq (f : ℂ → ℂ) (hq : 0 < q) :
    (∑ U ∈ Collar.block 2, ∑ w ∈ nthRootsFinset q (1 : ℂ),
        velocity U w * f (extended U w)) =
      ∑ w ∈ nthRootsFinset q (1 : ℂ), w * f (-1 + w / 4) := by
  have hcard : (Collar.block 2).card = 1 := by
    by_contra hne
    have harea := Collar.area_block 2
    rw [area, layer_two, Interior.bulb_area] at harea
    have hpos : 0 < (Collar.block 2).card := by
      rw [Finset.card_pos]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at harea
      linarith [Real.pi_pos]
    have hge2 : 2 ≤ (Collar.block 2).card := by omega
    have hsum : ∑ U ∈ Collar.block 2, volume.real U.val =
        ((Collar.block 2).card : ℝ) * (π / 16) := by
      have heach : ∀ U ∈ Collar.block 2, volume.real U.val = π / 16 := by
        intro U hU
        have hlim : Tendsto (sample U) atTop (𝓝 (volume.real U.val : ℂ)) := sample_limit U
        have hconst : Tendsto (sample U) atTop (𝓝 ((π : ℂ) / 16)) := by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_gt_atTop 1] with n hn
          exact (sample_two (Collar.mem_block.mp hU) hn).symm
        have heq := tendsto_nhds_unique hlim hconst
        exact_mod_cast heq
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at harea
    have h2 : (2 : ℝ) ≤ ((Collar.block 2).card : ℝ) := by exact_mod_cast hge2
    nlinarith [Real.pi_pos]
  obtain ⟨U₂, hU₂⟩ := Finset.card_eq_one.mp hcard
  have hp2 : period U₂ = 2 := Collar.mem_block.mp (by rw [hU₂]; exact Finset.mem_singleton_self U₂)
  rw [hU₂, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 : ‖w‖ = 1 := by
    have hpow := (mem_nthRootsFinset hq (1 : ℂ)).mp hw
    have hnorm : ‖w‖ ^ q = 1 := by rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hq.ne').mp hnorm
  rw [period_two_velocity hp2 hw1, (period_two hp2 hw1).eq_of_nhds]

/-- At period 2, the incoming parabolic velocity equals 1. -/
public theorem velocity_sum_two :
    (∑ U ∈ Collar.block 2, velocity U 1) = 1 := by
  have h := bulb_block_eq (fun _ ↦ (1 : ℂ)) (by decide : 0 < 1)
  have h1 : nthRootsFinset 1 (1 : ℂ) = {1} := by
    ext w; simp [mem_nthRootsFinset (by decide : 0 < 1)]
  simpa [h1] using h

/-- For every prime p and k with 2 * k + 2 < p, the k-th holomorphic moment
of incoming parabolic velocities at period p vanishes identically. -/
public theorem velocity_moment_prime (hp : p.Prime) (hk : 2 * k + 2 < p) :
    (∑ U ∈ Collar.block p, velocity U 1 * (extended U 1) ^ k) = 0 := by
  have t := cancellation hp.pos (fun z ↦ z ^ k)
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_self hp.pos] at t
  have h1 : nthRootsFinset 1 (1 : ℂ) = {1} := by
    ext w; simp [mem_nthRootsFinset (by decide : 0 < 1)]
  simp only [h1, Finset.sum_singleton] at t
  rw [cardioid_block_eq (fun z ↦ z ^ k) hp.pos] at t
  have hcard0 :
      (∑ w ∈ nthRootsFinset p (1 : ℂ),
        w * (1 / 2 - w / 2) * (Interior.parameter w) ^ k) = 0 := by
    have hexpand : ∀ w : ℂ,
        w * (1 / 2 - w / 2) * (Interior.parameter w) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) *
            ((1 / 2 : ℂ) * w ^ (k + 1 + j) - (1 / 2 : ℂ) * w ^ (k + 2 + j)) := by
      intro w
      have hpar : Interior.parameter w = w * ((-1 / 4 : ℂ) * w + 1 / 2) := by
        unfold Interior.parameter; ring
      rw [hpar, mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      have h1' : w * (w ^ k * w ^ j) = w ^ (k + 1 + j) := by
        rw [← pow_add, ← pow_succ']; ring_nf
      have h2' : w * (w * (w ^ k * w ^ j)) = w ^ (k + 2 + j) := by
        rw [← pow_add, ← pow_succ', ← pow_succ']; ring_nf
      linear_combination
        (1 / 2 : ℂ) * ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) * h1' -
        (1 / 2 : ℂ) * ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) * h2'
    have hrew :
        (∑ w ∈ nthRootsFinset p (1 : ℂ), w * (1 / 2 - w / 2) * (Interior.parameter w) ^ k) =
        ∑ w ∈ nthRootsFinset p (1 : ℂ), ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) *
            ((1 / 2 : ℂ) * w ^ (k + 1 + j) - (1 / 2 : ℂ) * w ^ (k + 2 + j)) :=
      Finset.sum_congr rfl fun w _ ↦ hexpand w
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      nthRoots_pow_sum (m := k + 1 + j) hp.pos (by omega) (by omega),
      nthRoots_pow_sum (m := k + 2 + j) hp.pos (by omega) (by omega)]
    ring
  rw [hcard0, zero_add] at t
  exact t

/-- For every odd prime p, the incoming parabolic velocities sum to 0. -/
public theorem velocity_sum_prime (hp : p.Prime) (h2 : p ≠ 2) :
    (∑ U ∈ Collar.block p, velocity U 1) = 0 := by
  have hk : 2 * 0 + 2 < p := by
    have := hp.two_le; omega
  simpa using velocity_moment_prime hp hk

/-- At period 3, the first holomorphic velocity moment equals 9 / 8. -/
public theorem velocity_moment_three :
    (∑ U ∈ Collar.block 3, velocity U 1 * extended U 1) = 9 / 8 := by
  have hp : Nat.Prime 3 := by decide
  have t := cancellation hp.pos (fun z ↦ z)
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_self hp.pos] at t
  have h1 : nthRootsFinset 1 (1 : ℂ) = {1} := by
    ext w; simp [mem_nthRootsFinset (by decide : 0 < 1)]
  simp only [h1, Finset.sum_singleton] at t
  rw [cardioid_block_eq (fun z ↦ z) hp.pos] at t
  have hcard : (∑ w ∈ nthRootsFinset 3 (1 : ℂ),
      w * (1 / 2 - w / 2) * Interior.parameter w) = -(9 / 8 : ℂ) := by
    have hrew : ∀ w ∈ nthRootsFinset 3 (1 : ℂ),
        w * (1 / 2 - w / 2) * Interior.parameter w =
        (1 / 4 : ℂ) * w ^ 2 - (3 / 8 : ℂ) + (1 / 8 : ℂ) * w := by
      intro w hw
      have hw3 : w ^ 3 = 1 := (mem_nthRootsFinset (by decide : 0 < 3) (1 : ℂ)).mp hw
      unfold Interior.parameter
      linear_combination (-(3 / 8 : ℂ) + (1 / 8 : ℂ) * w) * hw3
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      nthRoots_pow_sum (by decide : 0 < 3) (by decide) (by decide),
      show (∑ w ∈ nthRootsFinset 3 (1 : ℂ), w) =
        ∑ w ∈ nthRootsFinset 3 (1 : ℂ), w ^ 1 by simp,
      nthRoots_pow_sum (by decide : 0 < 3) (by decide) (by decide),
      nthRoots_const_sum (by decide : 0 < 3)]
    norm_num
  rw [hcard] at t
  linear_combination t

/-- At period 4, the incoming parabolic velocities sum to 0. -/
public theorem velocity_sum_four :
    (∑ U ∈ Collar.block 4, velocity U 1) = 0 := by
  have t := cancellation (by decide : 0 < 4) (fun _ ↦ (1 : ℂ))
  have hdiv : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hdiv] at t
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Nat.div_one, show (4 : ℕ) / 2 = 2 from rfl, Nat.div_self (by decide : 0 < 4),
    mul_one] at t
  have h1 : nthRootsFinset 1 (1 : ℂ) = {1} := by
    ext w; simp [mem_nthRootsFinset (by decide : 0 < 1)]
  simp only [h1, Finset.sum_singleton] at t
  have hc : (∑ U ∈ Collar.block 1, ∑ w ∈ nthRootsFinset 4 (1 : ℂ), velocity U w) = 0 := by
    have h := cardioid_block_eq (fun _ ↦ (1 : ℂ)) (by decide : 0 < 4)
    simp only [mul_one] at h
    rw [h]
    have hrew : ∀ w : ℂ, w * (1 / 2 - w / 2) = (1 / 2 : ℂ) * w ^ 1 - (1 / 2 : ℂ) * w ^ 2 := by
      intro w; ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      nthRoots_pow_sum (by decide : 0 < 4) (by decide) (by decide),
      nthRoots_pow_sum (by decide : 0 < 4) (by decide) (by decide)]
    ring
  have hb : (∑ U ∈ Collar.block 2, ∑ w ∈ nthRootsFinset 2 (1 : ℂ), velocity U w) = 0 := by
    have h := bulb_block_eq (fun _ ↦ (1 : ℂ)) (by decide : 0 < 2)
    simp only [mul_one] at h
    rw [h]
    simpa using nthRoots_pow_sum (by decide : 0 < 2) (m := 1) (by decide) (by decide)
  rw [hc, hb, zero_add, zero_add] at t
  exact t

/-- At period 4, the first holomorphic velocity moment equals -1. -/
public theorem velocity_moment_four :
    (∑ U ∈ Collar.block 4, velocity U 1 * extended U 1) = -1 := by
  have t := cancellation (by decide : 0 < 4) (fun z ↦ z)
  have hdiv : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hdiv] at t
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Nat.div_one, show (4 : ℕ) / 2 = 2 from rfl, Nat.div_self (by decide : 0 < 4)] at t
  have h1 : nthRootsFinset 1 (1 : ℂ) = {1} := by
    ext w; simp [mem_nthRootsFinset (by decide : 0 < 1)]
  simp only [h1, Finset.sum_singleton] at t
  rw [cardioid_block_eq (fun z ↦ z) (by decide : 0 < 4),
      bulb_block_eq (fun z ↦ z) (by decide : 0 < 2)] at t
  have hc : (∑ w ∈ nthRootsFinset 4 (1 : ℂ),
      w * (1 / 2 - w / 2) * Interior.parameter w) = 1 / 2 := by
    have hrew : ∀ w ∈ nthRootsFinset 4 (1 : ℂ),
        w * (1 / 2 - w / 2) * Interior.parameter w =
        (1 / 4 : ℂ) * w ^ 2 - (3 / 8 : ℂ) * w ^ 3 + (1 / 8 : ℂ) := by
      intro w hw
      have hw4 : w ^ 4 = 1 := (mem_nthRootsFinset (by decide : 0 < 4) (1 : ℂ)).mp hw
      unfold Interior.parameter
      linear_combination (1 / 8 : ℂ) * hw4
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      nthRoots_pow_sum (by decide : 0 < 4) (by decide) (by decide),
      nthRoots_pow_sum (by decide : 0 < 4) (by decide) (by decide),
      nthRoots_const_sum (by decide : 0 < 4)]
    norm_num
  have hb : (∑ w ∈ nthRootsFinset 2 (1 : ℂ), w * (-1 + w / 4)) = 1 / 2 := by
    have hrew : ∀ w ∈ nthRootsFinset 2 (1 : ℂ),
        w * (-1 + w / 4) = -(w ^ 1) + (1 / 4 : ℂ) := by
      intro w hw
      have hw2 : w ^ 2 = 1 := (mem_nthRootsFinset (by decide : 0 < 2) (1 : ℂ)).mp hw
      linear_combination (1 / 4 : ℂ) * hw2
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      nthRoots_pow_sum (by decide : 0 < 2) (by decide) (by decide),
      nthRoots_const_sum (by decide : 0 < 2)]
    norm_num
  rw [hc, hb] at t
  linear_combination t

end
end MandelbrotArea.Periods.RadialSum
