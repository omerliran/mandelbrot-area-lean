module

public import MandelbrotArea.RadialSumComposite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Critical-degree holomorphic and anti-holomorphic parabolic velocity moments

For every prime period p, this module evaluates the exact incoming parabolic
velocity moments ∑_{period U = p} velocity U 1 * f (extended U 1) for:
- the critical holomorphic degree f(z) = z^((p - 1) / 2) at every odd prime p:
    (-1)^((p + 1) / 2) * p^2 / 2^p,
- anti-holomorphic moments f(z) = (conj z)^k:
  - k = 1 (all primes p): -(3 / 8) * p,
  - k = 2 (primes p ≥ 5): p / 8, and at p = 3: 9 / 32,
  - k ≥ 3 (primes p ≥ 2 * k): 0.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U : ↑components} {z w : ℂ} {p q k m : ℕ}

/-- The sum of (conj w)^m over all q-th roots of unity vanishes for 0 < m < q. -/
public lemma nthRoots_conj_pow_sum (hq : 0 < q) (hm0 : 0 < m) (hmq : m < q) :
    (∑ w ∈ nthRootsFinset q (1 : ℂ), (conj w) ^ m) = 0 := by
  have h : (∑ w ∈ nthRootsFinset q (1 : ℂ), (conj w) ^ m) =
      conj (∑ w ∈ nthRootsFinset q (1 : ℂ), w ^ m) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ (map_pow _ w m).symm
  rw [h, nthRoots_pow_sum hq hm0 hmq, map_zero]

private lemma cardioid_prime_cancel (hp : p.Prime) (f : ℂ → ℂ) :
    (∑ U ∈ Collar.block p, velocity U 1 * f (extended U 1)) =
      -(∑ w ∈ nthRootsFinset p (1 : ℂ),
        w * (1 / 2 - w / 2) * f (Interior.parameter w)) := by
  have t := cancellation hp.pos f
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_self hp.pos] at t
  have h1 : nthRootsFinset 1 (1 : ℂ) = {1} := by
    ext w; simp [mem_nthRootsFinset (by decide : 0 < 1)]
  simp only [h1, Finset.sum_singleton] at t
  rw [cardioid_block_eq f hp.pos] at t
  linear_combination t

/-- For every odd prime p, the critical-degree holomorphic velocity moment
at degree k = (p - 1) / 2 has the exact nonzero closed form
(-1)^((p + 1) / 2) * p^2 / 2^p. -/
public theorem velocity_moment_critical (hp : p.Prime) (h2 : p ≠ 2) :
    (∑ U ∈ Collar.block p, velocity U 1 * (extended U 1) ^ ((p - 1) / 2)) =
      (-1 : ℂ) ^ ((p + 1) / 2) * (p : ℂ) ^ 2 / (2 : ℂ) ^ p := by
  have hodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | h
    · exact False.elim (h2 rfl)
    · exact h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set k := (p - 1) / 2 with hk_def
  have hp_eq : p = 2 * k + 1 := by omega
  have hk_pos : 1 ≤ k := by omega
  have hsucc_eq : (p + 1) / 2 = k + 1 := by omega
  rw [cardioid_prime_cancel hp (fun z ↦ z ^ k)]
  have hexpand : ∀ w ∈ nthRootsFinset p (1 : ℂ),
      w * (1 / 2 - w / 2) * (Interior.parameter w) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) *
          ((1 / 2 : ℂ) * w ^ (k + 1 + j) - (1 / 2 : ℂ) * w ^ (k + 2 + j)) := by
    intro w _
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
  have hsum_eq :
      (∑ w ∈ nthRootsFinset p (1 : ℂ), w * (1 / 2 - w / 2) * (Interior.parameter w) ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) *
          ((1 / 2 : ℂ) * (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 1 + j)) -
           (1 / 2 : ℂ) * (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 2 + j))) := by
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Evaluate each j ∈ range (k + 1): only j = k (first sum, exponent p) and
  -- j = k - 1 (second sum, exponent p) survive!
  have hterm_zero : ∀ j ∈ Finset.range (k + 1), j ≠ k → j ≠ k - 1 →
      ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) *
        ((1 / 2 : ℂ) * (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 1 + j)) -
         (1 / 2 : ℂ) * (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 2 + j))) = 0 := by
    intro j hj hjk hjk1
    have hjlt : j < k - 1 := by
      have := Finset.mem_range.mp hj; omega
    rw [nthRoots_pow_sum hp.pos (by omega) (by omega),
        nthRoots_pow_sum hp.pos (by omega) (by omega)]
    ring
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hk1_mem : k - 1 ∈ (Finset.range (k + 1)).erase k :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [hsum_eq, ← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk1_mem]
  have hrest : ∑ j ∈ ((Finset.range (k + 1)).erase k).erase (k - 1),
      ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) *
        ((1 / 2 : ℂ) * (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 1 + j)) -
         (1 / 2 : ℂ) * (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 2 + j))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h1 := Finset.mem_erase.mp hj
    have h2 := Finset.mem_erase.mp h1.2
    exact hterm_zero j h2.2 h2.1 h1.1
  rw [hrest, add_zero]
  -- Evaluate j = k term: exponent k+1+k = p, exponent k+2+k = p+1
  have hpow_p : (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 1 + k)) = (p : ℂ) := by
    have hrew : ∀ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 1 + k) = 1 := by
      intro w hw
      rw [show k + 1 + k = p by omega]
      exact (mem_nthRootsFinset hp.pos (1 : ℂ)).mp hw
    rw [Finset.sum_congr rfl hrew, nthRoots_const_sum hp.pos, mul_one]
  have hpow_p1 : (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 2 + k)) = 0 := by
    have hrew : ∀ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 2 + k) = w ^ 1 := by
      intro w hw
      have hwp : w ^ p = 1 := (mem_nthRootsFinset hp.pos (1 : ℂ)).mp hw
      rw [show k + 2 + k = p + 1 by omega, pow_succ, hwp, one_mul, pow_one]
    rw [Finset.sum_congr rfl hrew, nthRoots_pow_sum hp.pos (by omega) (by omega)]
  -- Evaluate j = k - 1 term: exponent k+1+(k-1) = p-1, exponent k+2+(k-1) = p
  have hpow_pm1 : (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 1 + (k - 1))) = 0 :=
    nthRoots_pow_sum hp.pos (by omega) (by omega)
  have hpow_p' : (∑ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 2 + (k - 1))) = (p : ℂ) := by
    have hrew : ∀ w ∈ nthRootsFinset p (1 : ℂ), w ^ (k + 2 + (k - 1)) = 1 := by
      intro w hw
      rw [show k + 2 + (k - 1) = p by omega]
      exact (mem_nthRootsFinset hp.pos (1 : ℂ)).mp hw
    rw [Finset.sum_congr rfl hrew, nthRoots_const_sum hp.pos, mul_one]
  rw [hpow_p, hpow_p1, hpow_pm1, hpow_p', Nat.choose_self, Nat.sub_self, pow_zero,
      show k - (k - 1) = 1 by omega, pow_one,
      show k.choose (k - 1) = k by
        have := Nat.choose_symm (show k - 1 ≤ k by omega)
        rw [show k - (k - 1) = 1 by omega, Nat.choose_one_right] at this
        exact this.symm]
  have hpow_neg : (-1 / 4 : ℂ) ^ k = (-1 : ℂ) ^ k / (2 : ℂ) ^ (2 * k) := by
    rw [show (-1 / 4 : ℂ) = (-1 : ℂ) / (2 : ℂ) ^ 2 by norm_num, div_pow, ← pow_mul]
  have hpow_neg1 : (-1 / 4 : ℂ) ^ (k - 1) = (-1 : ℂ) ^ (k - 1) / (2 : ℂ) ^ (2 * (k - 1)) := by
    rw [show (-1 / 4 : ℂ) = (-1 : ℂ) / (2 : ℂ) ^ 2 by norm_num, div_pow, ← pow_mul]
  rw [hpow_neg, hpow_neg1, hsucc_eq, hp_eq]
  have h2k : (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ (2 * (k - 1)) * 4 := by
    have h : 2 * k = 2 * (k - 1) + 2 := by omega
    rw [h, pow_add]; norm_num
  have hm1 : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k - 1)) := by
    have h : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h, pow_succ]
    ring
  have h2p : (2 : ℂ) ^ (2 * k + 1) = (2 : ℂ) ^ (2 * (k - 1)) * 8 := by
    rw [pow_succ, h2k]; ring
  have h2ne : (2 : ℂ) ^ (2 * (k - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h2p, h2k, pow_succ, hm1]
  push_cast
  field_simp [h2ne]
  ring

/-- For every prime p (including p = 2), the first anti-holomorphic velocity moment
equals -(3 / 8) * p. -/
public theorem velocity_conj_moment_one (hp : p.Prime) :
    (∑ U ∈ Collar.block p, velocity U 1 * conj (extended U 1)) = -(3 / 8 : ℂ) * (p : ℂ) := by
  rw [cardioid_prime_cancel hp conj]
  have hrew : ∀ w ∈ nthRootsFinset p (1 : ℂ),
      w * (1 / 2 - w / 2) * conj (Interior.parameter w) =
      (3 / 8 : ℂ) - (1 / 4 : ℂ) * w ^ 1 - (1 / 8 : ℂ) * (conj w) ^ 1 := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by
      have hpow := (mem_nthRootsFinset hp.pos (1 : ℂ)).mp hw
      have hnorm : ‖w‖ ^ p = 1 := by rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hp.ne_zero).mp hnorm
    have hwc : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw1]; simp
    unfold Interior.parameter
    simp only [map_sub, map_div₀, map_ofNat, map_pow, pow_one]
    linear_combination
      ((1 / 4 : ℂ) - (1 / 4 : ℂ) * w - (1 / 8 : ℂ) * conj w +
        (1 / 8 : ℂ) * (w * conj w + 1)) * hwc
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      nthRoots_const_sum hp.pos,
      nthRoots_pow_sum hp.pos (by decide) hp.one_lt,
      nthRoots_conj_pow_sum hp.pos (by decide) hp.one_lt]
  ring

/-- For every prime p ≥ 5, the second anti-holomorphic velocity moment equals p / 8. -/
public theorem velocity_conj_moment_two (hp : p.Prime) (h5 : 5 ≤ p) :
    (∑ U ∈ Collar.block p, velocity U 1 * (conj (extended U 1)) ^ 2) = (p : ℂ) / 8 := by
  rw [cardioid_prime_cancel hp (fun z ↦ (conj z) ^ 2)]
  have hrew : ∀ w ∈ nthRootsFinset p (1 : ℂ),
      w * (1 / 2 - w / 2) * (conj (Interior.parameter w)) ^ 2 =
      -(1 / 8 : ℂ) + (1 / 4 : ℂ) * (conj w) ^ 1 - (5 / 32 : ℂ) * (conj w) ^ 2 +
        (1 / 32 : ℂ) * (conj w) ^ 3 := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by
      have hpow := (mem_nthRootsFinset hp.pos (1 : ℂ)).mp hw
      have hnorm : ‖w‖ ^ p = 1 := by rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hp.ne_zero).mp hnorm
    have hwc : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw1]; simp
    unfold Interior.parameter
    simp only [map_sub, map_div₀, map_ofNat, map_pow, pow_one]
    linear_combination
      ((1 / 8 : ℂ) * conj w - (1 / 8 : ℂ) * (conj w) ^ 2 + (1 / 32 : ℂ) * (conj w) ^ 3) * hwc +
      (-(1 / 8 : ℂ) * w * conj w + (1 / 8 : ℂ) * w * (conj w) ^ 2 -
        (1 / 32 : ℂ) * w * (conj w) ^ 3) * hwc +
      (-(1 / 8 : ℂ) + (1 / 8 : ℂ) * conj w - (1 / 32 : ℂ) * (conj w) ^ 2) * hwc
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      nthRoots_const_sum hp.pos,
      nthRoots_conj_pow_sum hp.pos (by decide) (by omega),
      nthRoots_conj_pow_sum hp.pos (by decide) (by omega),
      nthRoots_conj_pow_sum hp.pos (by decide) (by omega)]
  ring

/-- At period 3, the second anti-holomorphic velocity moment equals 9 / 32. -/
public theorem velocity_conj_moment_two_three :
    (∑ U ∈ Collar.block 3, velocity U 1 * (conj (extended U 1)) ^ 2) = 9 / 32 := by
  have hp : Nat.Prime 3 := by decide
  rw [cardioid_prime_cancel hp (fun z ↦ (conj z) ^ 2)]
  have hrew : ∀ w ∈ nthRootsFinset 3 (1 : ℂ),
      w * (1 / 2 - w / 2) * (conj (Interior.parameter w)) ^ 2 =
      -(3 / 32 : ℂ) + (1 / 4 : ℂ) * (conj w) ^ 1 - (5 / 32 : ℂ) * (conj w) ^ 2 := by
    intro w hw
    have hw3 : w ^ 3 = 1 := (mem_nthRootsFinset (by decide : 0 < 3) (1 : ℂ)).mp hw
    have hcw3 : (conj w) ^ 3 = 1 := by rw [← map_pow, hw3, map_one]
    have hw1 : ‖w‖ = 1 := by
      have hnorm : ‖w‖ ^ 3 = 1 := by rw [← norm_pow, hw3, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by decide)).mp hnorm
    have hwc : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw1]; simp
    unfold Interior.parameter
    simp only [map_sub, map_div₀, map_ofNat, map_pow, pow_one]
    linear_combination
      ((1 / 8 : ℂ) * conj w - (1 / 8 : ℂ) * (conj w) ^ 2 + (1 / 32 : ℂ) * (conj w) ^ 3) * hwc +
      (-(1 / 8 : ℂ) * w * conj w + (1 / 8 : ℂ) * w * (conj w) ^ 2 -
        (1 / 32 : ℂ) * w * (conj w) ^ 3) * hwc +
      (-(1 / 8 : ℂ) + (1 / 8 : ℂ) * conj w - (1 / 32 : ℂ) * (conj w) ^ 2) * hwc +
      (1 / 32 : ℂ) * hcw3
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      nthRoots_const_sum (by decide : 0 < 3),
      nthRoots_conj_pow_sum (by decide : 0 < 3) (by decide) (by decide),
      nthRoots_conj_pow_sum (by decide : 0 < 3) (by decide) (by decide)]
  norm_num

/-- For every k ≥ 3 and every prime p ≥ 2 * k, the k-th anti-holomorphic
incoming parabolic velocity moment vanishes identically. -/
public theorem velocity_conj_moment_vanish (hp : p.Prime) (hk3 : 3 ≤ k) (hpk : 2 * k ≤ p) :
    (∑ U ∈ Collar.block p, velocity U 1 * (conj (extended U 1)) ^ k) = 0 := by
  rw [cardioid_prime_cancel hp (fun z ↦ (conj z) ^ k)]
  suffices h0 : (∑ w ∈ nthRootsFinset p (1 : ℂ),
      w * (1 / 2 - w / 2) * (conj (Interior.parameter w)) ^ k) = 0 by
    rw [h0, neg_zero]
  have hexpand : ∀ w ∈ nthRootsFinset p (1 : ℂ),
      w * (1 / 2 - w / 2) * (conj (Interior.parameter w)) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) *
          ((1 / 2 : ℂ) * (conj w) ^ (k - 1 + j) - (1 / 2 : ℂ) * (conj w) ^ (k - 2 + j)) := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by
      have hpow := (mem_nthRootsFinset hp.pos (1 : ℂ)).mp hw
      have hnorm : ‖w‖ ^ p = 1 := by rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hp.ne_zero).mp hnorm
    have hwc : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw1]; simp
    have hpar : conj (Interior.parameter w) = conj w * ((-1 / 4 : ℂ) * conj w + 1 / 2) := by
      unfold Interior.parameter
      simp only [map_sub, map_div₀, map_ofNat, map_pow]
      ring
    rw [hpar, mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    have h1' : w * ((conj w) ^ k * (conj w) ^ j) = (conj w) ^ (k - 1 + j) := by
      have hk1 : k = (k - 1) + 1 := by omega
      calc
        w * ((conj w) ^ k * (conj w) ^ j)
            = (w * conj w) * (conj w) ^ (k - 1) * (conj w) ^ j := by
                conv_lhs => rw [hk1, pow_succ]
                ring
        _ = (conj w) ^ (k - 1 + j) := by rw [hwc, one_mul, pow_add]
    have h2' : w * (w * ((conj w) ^ k * (conj w) ^ j)) = (conj w) ^ (k - 2 + j) := by
      have hk2 : k = (k - 2) + 2 := by omega
      calc
        w * (w * ((conj w) ^ k * (conj w) ^ j))
            = (w * conj w) * (w * conj w) * (conj w) ^ (k - 2) * (conj w) ^ j := by
                conv_lhs => rw [hk2, pow_add, sq]
                ring
        _ = (conj w) ^ (k - 2 + j) := by rw [hwc, one_mul, one_mul, pow_add]
    linear_combination
      (1 / 2 : ℂ) * ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) * h1' -
      (1 / 2 : ℂ) * ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) * h2'
  have hrew :
      (∑ w ∈ nthRootsFinset p (1 : ℂ), w * (1 / 2 - w / 2) * (conj (Interior.parameter w)) ^ k) =
      ∑ w ∈ nthRootsFinset p (1 : ℂ), ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * (-1 / 4 : ℂ) ^ j * (1 / 2 : ℂ) ^ (k - j)) *
          ((1 / 2 : ℂ) * (conj w) ^ (k - 1 + j) - (1 / 2 : ℂ) * (conj w) ^ (k - 2 + j)) :=
    Finset.sum_congr rfl hexpand
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      nthRoots_conj_pow_sum (m := k - 1 + j) hp.pos (by omega) (by omega),
      nthRoots_conj_pow_sum (m := k - 2 + j) hp.pos (by omega) (by omega)]
  ring

end
end MandelbrotArea.Periods.RadialSum
