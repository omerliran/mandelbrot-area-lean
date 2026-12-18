module

public import MandelbrotArea.AlternatingMass
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial zeta with one alternating coordinate

The same sign character is used in every dimension. The value
at one is an ordinary sum at a point of absolute convergence.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.AlternatingZeta
noncomputable section

open MvPolynomial PolynomialGrid

variable {ι : Type} {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

variable {q : Poly ι}

@[expose] public def power (q : Poly ι) (x : Point ι) (s : ℂ) :=
  (sign x.2.1:ℂ) * ((atPoint q x:ℝ):ℂ)^(-s)

@[expose] public def Z (q : Poly ι) (s : ℂ) := ∑' x, power q x s

public theorem at_one (q : Poly ι) :
    Z q 1 = ((∑' x, twisted q x : ℝ):ℂ) := by
  simp [Z,power,twisted,term,Complex.ofReal_tsum,Complex.cpow_neg]

public structure Regular (q : Poly ι) : Prop where
  lattice : ∀ x, 1 ≤ atPoint q x
  total : Summable (term q)

public theorem valid [Fintype ι] (h : Summable (PolynomialGrid.weight p i)) :
    Regular (poly p i) := ⟨positive p i,summable h⟩

namespace Regular

variable (h : Regular q)
include h

public lemma lower (x : Point ι) : (1:ℝ) ≤ atPoint q x := by exact_mod_cast h.lattice x

public lemma diff (x : Point ι) : Differentiable ℂ (power q x) := by
  have t : (0:ℝ) < atPoint q x := zero_lt_one.trans_le (h.lower x)
  exact (differentiable_id.neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr t.ne'))).const_mul _

public lemma majorant (x : Point ι) {s : ℂ} (hs : 1 ≤ s.re) : ‖power q x s‖ ≤ term q x := by
  have k : ‖(sign x.2.1:ℂ)‖ = 1 := by unfold sign; split <;> simp
  rw [power,norm_mul,k,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le (h.lower x)),
    Complex.neg_re,term,one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (h.lower x) (neg_le_neg hs)

public theorem convergence {s : ℂ} (hs : 1 ≤ s.re) : Summable (fun x ↦ power q x s) :=
  h.total.of_norm_bounded (fun x ↦ h.majorant x hs)

public theorem continuous : ContinuousOn (Z q) {s : ℂ | 1 ≤ s.re} :=
  continuousOn_tsum (f := power q) (fun x ↦ (h.diff x).continuous.continuousOn)
    h.total fun x _ hs ↦ h.majorant x hs

public theorem analytic : AnalyticOnNhd ℂ (Z q) {s : ℂ | 1 < s.re} := by
  have u : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm (F := power q) h.total
    (fun x ↦ (h.diff x).differentiableOn) u (fun x _ hs ↦ h.majorant x (le_of_lt hs))).analyticOnNhd u

end Regular

end
end MandelbrotArea.AlternatingZeta
