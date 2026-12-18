module

public import MandelbrotArea.CubicTerms
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Absolute summability on the full lattice

The cubic area calculation reduces to four pairings. Keeping independent
parameters on the two sides proves the identity for the bilinear form.
-/

open Filter Metric Function MeasureTheory Finset MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

namespace ProductSeries

public abbrev Triple := ℕ × ℕ × ℕ

@[expose] public def cell (x y X Y : ℂ) (h g : ℕ) (t : Triple) : ℂ :=
  (term x y h t.1 t.2.1 * term X Y g t.1 t.2.2) / (t.1+1:ℂ)

@[expose] public def pair (x y X Y : ℂ) (h g n : ℕ) : ℂ :=
  part x y h n * part X Y g n / (n+1:ℂ)

variable {x y X Y : ℂ} {h g n j k : ℕ}

public lemma cell_support (v : cell x y X Y h g (n,j,k) ≠ 0) :
    h+2*j ≤ n ∧ g+2*k ≤ n := by
  unfold cell at v
  by_contra! t
  by_cases d : h+2*j ≤ n
  · simp [term_zero (t d)] at v
  · simp [term_zero (lt_of_not_ge d)] at v

private lemma exp_bound (e : Small x y) (f : Small X Y) (h g n j k : ℕ) :
    ‖cell x y X Y h g (n,j,k)‖ ≤
      ((8/5*6^h)*(8/5*6^g)) * ((1/2)^n*((1/2)^j*(1/2)^k)) := by
  by_cases w : cell x y X Y h g (n,j,k) = 0
  · rw [w,norm_zero]; positivity
  have l := cell_support w
  have t : ((4:ℝ)/15)^n * (4/15)^n ≤ (1/2)^n * ((1/2)^j * (1/2)^k) := by
    rw [← mul_pow,← pow_add,← pow_add]
    calc
      _ ≤ (((1:ℝ)/2)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  change ‖term x y h n j * term X Y g n k / (n+1:ℂ)‖ ≤ _
  rw [norm_div,norm_mul,show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by simpa using Complex.norm_natCast (n+1)]
  refine (div_le_self (by positivity) (by simp)).trans ?_
  refine (mul_le_mul (term_bound e h n j) (term_bound f g n k) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left t (by positivity)

public theorem cell_summable (e : Small x y) (f : Small X Y) (h g : ℕ) :
    Summable (cell x y X Y h g) := by
  have a := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).summable
  have b := a.mul_of_nonneg a (fun _ ↦ by dsimp; positivity) (fun _ ↦ by dsimp; positivity)
  have c := a.mul_of_nonneg b (fun _ ↦ by dsimp; positivity) (fun _ ↦ by dsimp; positivity)
  exact Summable.of_norm_bounded (c.mul_left ((8/5*6^h)*(8/5*6^g)))
    fun t ↦ exp_bound e f h g t.1 t.2.1 t.2.2

public lemma row (x y X Y : ℂ) (h g n : ℕ) :
    ∑' v : ℕ × ℕ, cell x y X Y h g (n,v) = pair x y X Y h g n := by
  have z : ∀ v ∉ range (n+1) ×ˢ range (n+1), cell x y X Y h g (n,v) = 0 := by
    rintro ⟨j,k⟩ q
    by_contra p
    have d := cell_support p
    apply q
    rw [mem_product,mem_range,mem_range]
    exact ⟨by dsimp; omega,by dsimp; omega⟩
  rw [tsum_eq_sum z,sum_product,pair,← sum_term,← sum_term]
  simp only [cell,div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]

public theorem pair_summable (e : Small x y) (f : Small X Y) (h g : ℕ) :
    Summable (pair x y X Y h g) := by
  have s := (cell_summable e f h g).prod
  simpa only [row] using s

public theorem pair_total (e : Small x y) (f : Small X Y) (h g : ℕ) :
    ∑' n, pair x y X Y h g n = ∑' z, cell x y X Y h g z := by
  rw [(cell_summable e f h g).tsum_prod]
  simp_rw [row]

end ProductSeries

end
end MandelbrotArea.Three
