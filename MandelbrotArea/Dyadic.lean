module

public import MandelbrotArea.Binary
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No polynomial recurrence for the dyadic partial sums

The coefficients may be polynomials in both the block number k and
the cutoff 2^k. Clearing denominators forces the leading coefficient
to be divisible by 2^(2^k), hence to vanish identically.
-/

open Filter Finset Polynomial

namespace MandelbrotArea.Binary

/-- For a polynomial P(X,Y) with integer coefficients, return P(k,2^k).
The outer polynomial variable represents Y. -/
@[expose] public noncomputable def value (p : ℤ[X][X]) (k : ℕ) : ℤ :=
  p.eval₂ (evalRingHom (k : ℤ)) ((2 : ℤ)^k)

/-- An integer polynomial divisible by 2^k for all large k vanishes.
For any fixed x, test the congruence at k = x + 2^(j+1). -/
private lemma vanish (p : ℤ[X]) (h : ∀ᶠ k : ℕ in atTop, (2 : ℤ)^k ∣ p.eval k) :
    p = 0 := by
  apply Polynomial.funext
  intro x
  rw [eval_zero]
  by_contra hx
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  let j := K + x.natAbs + (p.eval x).natAbs + 1
  have ht : (j : ℤ) < 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  let k := ((2 : ℤ)^(j+1) + x).toNat
  have big : (j : ℤ) ≤ 2^(j+1) + x := by
    rw [pow_succ]
    have : x.natAbs ≤ j := by unfold j; omega
    omega
  have ek : (k : ℤ) = 2^(j+1) + x := Int.toNat_of_nonneg (by omega)
  have hj : j ≤ k := by omega
  have hjK : K ≤ k := le_trans (by unfold j; omega) hj
  have a : (2 : ℤ)^j ∣ p.eval k := (pow_dvd_pow _ hj).trans (hK k hjK)
  have b : (2 : ℤ)^j ∣ (k : ℤ) - x := by
    rw [ek, add_sub_cancel_right]
    exact pow_dvd_pow _ (by omega)
  have d := dvd_sub a (b.trans (sub_dvd_eval_sub (k : ℤ) x p))
  rw [sub_sub_cancel] at d
  have l := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natAbs_dvd_natAbs.mpr d)
  have : (p.eval x).natAbs < j := by unfold j; omega
  omega

private lemma split_value (p : ℤ[X][X]) (k : ℕ) :
    value p k = value p.divX k * (2 : ℤ)^k + (p.coeff 0).eval (k : ℤ) := by
  have e := congrArg (fun r ↦ value r k) (divX_mul_X_add p)
  simpa only [value, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coe_evalRingHom] using e.symm

private lemma vanish₂ (p : ℤ[X][X])
    (h : ∀ r : ℕ, ∀ᶠ k : ℕ in atTop, (2 : ℤ)^(r*k) ∣ value p k) : p = 0 := by
  by_cases hp : p = 0
  · exact hp
  have h0 : p.coeff 0 = 0 := by
    apply vanish
    filter_upwards [h 1] with k hk
    rw [one_mul, split_value] at hk
    exact (dvd_add_right (dvd_mul_left _ _)).mp hk
  have hd : p.divX = 0 := by
    apply vanish₂
    intro r
    filter_upwards [h (r+1)] with k hk
    rw [add_mul, one_mul, pow_add, split_value, h0, eval_zero, add_zero] at hk
    exact (mul_dvd_mul_iff_right (by positivity : (2 : ℤ)^k ≠ 0)).mp hk
  simpa [hd, h0] using (divX_mul_X_add p).symm
termination_by p.degree
decreasing_by exact degree_divX_lt hp

private lemma growth (r : ℕ) : ∀ᶠ k : ℕ in atTop, r*k ≤ 2^k := by
  filter_upwards [eventually_ge_atTop (4*r)] with k hk
  have hl := Nat.lt_two_pow_self (n := k/2)
  have hr := Nat.lt_two_pow_self (n := k-k/2)
  calc
    r*k ≤ r*(2*(k-k/2)) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*r)*(k-k/2) := by ring
    _ ≤ 2^(k/2) * 2^(k-k/2) := Nat.mul_le_mul (by omega) hr.le
    _ = 2^k := by rw [← pow_add, Nat.add_sub_of_le (by omega)]

private lemma exp_le (k m : ℕ) : 2^k ≤ exponent (k+m) := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right k m)
  have := Nat.two_pow_pos k
  unfold exponent
  omega

private lemma exp_gap (k : ℕ) {i m : ℕ} (hi : i < m) :
    exponent (k+i) + 2^k ≤ exponent (k+m) := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right k i)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+i+1 ≤ k+m by omega)
  rw [pow_succ] at b
  have := Nat.two_pow_pos k
  unfold exponent
  omega

private lemma clear_term (p : ℤ) (D j : ℕ) (hj : 0 < j) (hD : exponent j ≤ D) :
    ((p * (2^(D-exponent j) * (factor (2^j)).num) : ℤ) : ℚ) =
    (2 : ℚ)^D * (p * factor (2^j)) := by
  have hn := Rat.mul_den_eq_num (factor (2^j))
  rw [denominator hj] at hn
  push_cast at hn ⊢
  rw [← hn]
  calc
    _ = 2^(D-exponent j) * (2 : ℚ)^exponent j * (p * factor (2^j)) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hD]

private lemma leading_dvd (k m : ℕ) (hk : 0 < k) (p : ℕ → ℤ) (q : ℤ)
    (h : ∑ i ∈ range (m+1), (p i : ℚ) * factor (2^(k+i)) = (q : ℚ)) :
    (2 : ℤ)^(2^k : ℕ) ∣ p m := by
  let D := exponent (k+m)
  let term := fun i ↦ p i * ((2 : ℤ)^(D-exponent (k+i)) * (factor (2^(k+i))).num)
  have hs : ∑ i ∈ range (m+1), term i = 2^D * q := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← h, mul_sum]
    refine sum_congr rfl fun i hi ↦ clear_term (p i) D _ (by omega) ?_
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    rcases hle.eq_or_lt with he | hl
    · subst i; exact le_rfl
    · exact le_trans (Nat.le_add_right _ _) (exp_gap k hl)
  have small : (2 : ℤ)^(2^k : ℕ) ∣ ∑ i ∈ range m, term i := by
    refine dvd_sum fun i hi ↦ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _) _
    unfold D
    have := exp_gap k (mem_range.mp hi)
    omega
  have large : (2 : ℤ)^(2^k : ℕ) ∣ 2^D * q := dvd_mul_of_dvd_left (pow_dvd_pow _ (exp_le k m)) _
  have hcop : IsCoprime ((2 : ℤ)^(2^k : ℕ)) (factor (2^(k+m))).num := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow]
    have c := (factor (2^(k+m))).reduced
    rw [denominator (by omega : 0 < k+m)] at c
    exact c.symm.coprime_dvd_left (pow_dvd_pow 2 (exp_le k m))
  apply hcop.dvd_of_dvd_mul_right
  rw [← hs, sum_range_succ] at large
  have ht := (dvd_add_right small).mp large
  simpa only [term, D, Nat.sub_self, pow_zero, one_mul] using ht

/-- There is no nontrivial eventual linear recurrence for the rational
factors at dyadic cutoffs, even with polynomials in both k and 2^k and
an inhomogeneous term. -/
public theorem no_dyadic_recurrence (m : ℕ) (p : ℕ → ℤ[X][X]) (q : ℤ[X][X])
    (h : ∀ᶠ k : ℕ in atTop,
      ∑ i ∈ range m, (value (p i) k : ℚ) * factor (2^(k+i)) = (value q k : ℚ)) :
    (∀ i < m, p i = 0) ∧ q = 0 := by
  induction m with
  | zero =>
    refine ⟨fun i hi ↦ by omega, vanish₂ q fun r ↦ ?_⟩
    filter_upwards [h] with k hk
    rw [range_zero, sum_empty, eq_comm, Int.cast_eq_zero] at hk
    rw [hk]
    exact dvd_zero _
  | succ m ih =>
    have hp : p m = 0 := by
      apply vanish₂
      intro r
      filter_upwards [h, growth r, eventually_gt_atTop 0] with k hk gr pos
      exact (pow_dvd_pow _ gr).trans
        (leading_dvd k m pos (fun i ↦ value (p i) k) (value q k) hk)
    obtain ⟨hs, hq⟩ := ih (by
      filter_upwards [h] with k hk
      simpa only [sum_range_succ, hp, value, eval₂_zero, Int.cast_zero, zero_mul,
        add_zero] using hk)
    refine ⟨fun i hi ↦ ?_, hq⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e | l
    · rwa [e]
    · exact hs i l

/-- The contribution from 2^k ≤ n < 2^(k+1), before multiplication by π. -/
@[expose] public def block (k : ℕ) : ℚ := factor (2^k) - factor (2^(k+1))

/-- In particular, the ratio of consecutive blocks cannot eventually be
a rational function of k and 2^k with rational coefficients. -/
public theorem no_block_ratio (a b : ℤ[X][X])
    (h : ∀ᶠ k : ℕ in atTop,
      (value b k : ℚ) * block (k+1) = (value a k : ℚ) * block k) :
    a = 0 ∧ b = 0 := by
  let p : ℕ → ℤ[X][X] := fun i ↦ if i = 0 then a else if i = 1 then -(a+b) else b
  have hrec : ∀ᶠ k : ℕ in atTop,
      ∑ i ∈ range 3, (value (p i) k : ℚ) * factor (2^(k+i)) = (value 0 k : ℚ) := by
    filter_upwards [h] with k hk
    simp [sum_range_succ, p, value]
    unfold block value at hk
    linear_combination -hk
  have e := (no_dyadic_recurrence 3 p 0 hrec).1
  exact ⟨e 0 (by decide), e 2 (by decide)⟩

end MandelbrotArea.Binary
