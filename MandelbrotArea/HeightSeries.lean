module

public import MandelbrotArea.PositiveRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A two-polynomial zeta function on its domain of ordinary convergence

The evaluation point is (1, -1). The second argument permits a
polynomial numerator at this point, with nonnegative coefficients
in the ordinary Dirichlet series after grouping by the first height.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.HeightZeta
noncomputable section

open PositiveZeta PolynomialGrid


open MvPolynomial

variable {ι : Type}

@[expose] public def powerPair (p q : MvPolynomial ι ℤ) (x : ι → ℕ) (s t : ℂ) :=
  power p x s * power q x t

@[expose] public def Z₂ (p q : MvPolynomial ι ℤ) (s t : ℂ) :=
  ∑' x, powerPair p q x s t

public theorem at_pair (p q : MvPolynomial ι ℤ) :
    Z₂ p q 1 (-1) = ((∑' x, term q p x : ℝ) : ℂ) := by
  simp [Z₂,powerPair,power,term,Complex.ofReal_tsum,Complex.cpow_neg,div_eq_mul_inv,mul_comm]

public structure Good (p q : MvPolynomial ι ℤ) [Fintype ι] : Prop where
  growth : ∀ x : ι → ℝ, (∀ j, 0 ≤ x j) → 4 * ∏ j, (x j + 1)^2 ≤ aeval x p
  lower : ∀ x : ι → ℝ, (∀ j, 0 ≤ x j) → 2 ≤ aeval x q
  converges : Summable (term q p)

variable [Fintype ι] {p q : MvPolynomial ι ℤ}

public theorem good {i : ι} {S : ℝ} (h : HasSum (PolynomialGrid.weight p i) S) :
    Good (P p i) (Q p i) :=
  ⟨orthant_P _ _,orthant_Q _ _,(corrected _ _ h).summable⟩

namespace Good
variable (h : Good p q)
include h

public lemma lattice (x : ι → ℕ) :
    4 * volumeFactor x ≤ (evalZ p x:ℝ) ∧ 2 ≤ (evalZ q x:ℝ) := by
  rw [at_lattice,at_lattice]
  exact ⟨h.growth _ (by intro; positivity),h.lower _ (by intro; positivity)⟩

public lemma minP (x : ι → ℕ) : (1:ℝ) ≤ evalZ p x :=
  (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4)
    (show 1 ≤ volumeFactor x from Finset.one_le_prod₀ (fun _ _ ↦ one_le_pow₀ (by simp)))).trans (h.lattice x).1

public lemma minQ (x : ι → ℕ) : (1:ℝ) ≤ evalZ q x := by linarith [(h.lattice x).2]

public lemma bound (x : ι → ℕ) {s t : ℂ} (a : 1 ≤ s.re) (b : -1 ≤ t.re) :
    ‖powerPair p q x s t‖ ≤ term q p x := by
  rw [powerPair,norm_mul,power,power,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le (h.minP x)),
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le (h.minQ x)),
    Complex.neg_re,Complex.neg_re,term,div_eq_inv_mul,← Real.rpow_neg_one]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (h.minP x) (neg_le_neg a)) ?_
    (Real.rpow_nonneg (zero_le_one.trans (h.minQ x)) _)
    (Real.rpow_nonneg (zero_le_one.trans (h.minP x)) _)
  exact (Real.rpow_le_rpow_of_exponent_le (h.minQ x)
    (show -t.re ≤ 1 by linarith)).trans_eq (Real.rpow_one _)

public theorem summable {s t : ℂ} (a : 1 ≤ s.re) (b : -1 ≤ t.re) :
    Summable (fun x ↦ powerPair p q x s t) :=
  h.converges.of_norm_bounded (fun x ↦ h.bound x a b)

end Good

end
end MandelbrotArea.HeightZeta
