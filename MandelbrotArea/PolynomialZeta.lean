module

public import MandelbrotArea.PositiveSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A one-variable zeta function of a positive polynomial

The boundary value is taken by ordinary absolute convergence. We use
no hypotheses about continuation across the line of convergence.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section

open PolynomialGrid MvPolynomial

variable {ι : Type} {q : MvPolynomial ι ℤ}

@[expose] public def power (q : MvPolynomial ι ℤ) (x : ι → ℕ) (s : ℂ) :=
  ((evalZ q x : ℝ) : ℂ) ^ (-s)

@[expose] public def Z (q : MvPolynomial ι ℤ) (s : ℂ) := ∑' x, power q x s

public theorem at_one (q : MvPolynomial ι ℤ) :
    Z q 1 = ((∑' x, coefficient q x : ℝ) : ℂ) := by
  simp [Z,power,coefficient,Complex.ofReal_tsum,Complex.cpow_neg]

public structure OnLattice (q : MvPolynomial ι ℤ) : Prop where
  lattice : ∀ x, 1 ≤ evalZ q x
  absolute : Summable (coefficient q)

public structure Admissible (q : MvPolynomial ι ℤ) : Prop extends OnLattice q where
  real_lower : ∀ x : ι → ℝ, (∀ j, 0 ≤ x j) → 1 ≤ aeval x q

public theorem Form.valid [Fintype ι] (b : Form) {p : MvPolynomial ι ℤ} {i : ι}
    (h : Summable (PolynomialGrid.weight p i)) : Admissible (b.poly p i) :=
  ⟨⟨b.lattice p i,b.absolute h⟩,b.orthant p i⟩

namespace OnLattice

variable (h : OnLattice q)
include h

public lemma lower (x : ι → ℕ) : (1:ℝ) ≤ evalZ q x := by exact_mod_cast h.lattice x

public lemma term (x : ι → ℕ) : Differentiable ℂ (power q x) := by
  have t : (0:ℝ) < evalZ q x := zero_lt_one.trans_le (h.lower x)
  exact differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr t.ne'))

public lemma bound (x : ι → ℕ) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖power q x s‖ ≤ coefficient q x := by
  rw [power,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le (h.lower x)),
    Complex.neg_re,coefficient,one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (h.lower x) (neg_le_neg hs)

public theorem summable {s : ℂ} (hs : 1 ≤ s.re) : Summable (fun x ↦ power q x s) :=
  h.absolute.of_norm_bounded (fun x ↦ h.bound x hs)

public theorem continuous : ContinuousOn (Z q) {s : ℂ | 1 ≤ s.re} :=
  continuousOn_tsum (f := power q) (fun x ↦ (h.term x).continuous.continuousOn)
    h.absolute fun x _ hs ↦ h.bound x hs

public theorem analytic : AnalyticOnNhd ℂ (Z q) {s : ℂ | 1 < s.re} := by
  have u : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm (F := power q) h.absolute
    (fun x ↦ (h.term x).differentiableOn) u (fun x _ hs ↦ h.bound x (le_of_lt hs))).analyticOnNhd u

end OnLattice

end
end MandelbrotArea.PositiveZeta
