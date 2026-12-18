module

public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Circular quadrature using the roots of unity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

@[expose] public def rotor (q : ℕ) := Complex.exp (2 * π * Complex.I / q)
@[expose] public def average (q : ℕ) (f : ℂ → ℂ) :=
  (∑ k ∈ Finset.range q, f (rotor q ^ k)) / (q:ℂ)

public theorem primitive (h : 0 < q) : IsPrimitiveRoot (rotor q) q :=
  Complex.isPrimitiveRoot_exp q h.ne'

public lemma unit (h : 0 < q) (k : ℕ) : ‖rotor q ^ k‖ = 1 := by
  rw [norm_pow,(primitive h).norm'_eq_one h.ne',one_pow]

public lemma average_le (h : 0 < q) (b : ∀ w, ‖w‖ = 1 → ‖f w‖ ≤ B) :
    ‖average q f‖ ≤ B := by
  rw [average,norm_div,Complex.norm_natCast]
  refine (div_le_iff₀ (by exact_mod_cast h : 0 < (q:ℝ))).mpr ?_
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ ↦ b _ (unit h k)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

@[expose] public def mode (i j : ℕ) (c z : ℂ) := (c * z^i) * conj (z^j)

public lemma diagonal (d : i < q) (e : j < q) (c : ℂ) :
    average q (mode i j c) = if i = j then c else 0 := by
  have h : 0 < q := Nat.zero_lt_of_lt d
  have eq (k : ℕ) : mode i j c (rotor q ^ k) =
      c * (rotor q ^ i * conj (rotor q ^ j)) ^ k := by
    rw [mode,pow_right_comm (rotor q) k i,pow_right_comm (rotor q) k j,
      mul_pow,map_pow,map_pow,mul_assoc]
  unfold average
  simp_rw [eq]
  rw [← Finset.mul_sum,Susceptibility.root_square (primitive h) d e]
  split
  · exact mul_div_cancel_right₀ c (by exact_mod_cast h.ne')
  · rw [mul_zero,zero_div]

public lemma average_error (h : 0 < q) (p : 1 ≤ r) (i j : ℕ) (c : ℂ) :
    ‖average q (mode i j c) - (if i = j then c else 0)‖ * r^q
       ≤ 2 * (‖c‖ * r^(i+j)) := by
  by_cases a : i+j < q
  · rw [diagonal (by omega : i < q) (by omega : j < q),sub_self,norm_zero,zero_mul]
    have hr : 0 < r := zero_lt_one.trans_le p
    positivity
  have t : ‖average q (mode i j c)‖ ≤ ‖c‖ := by
    apply average_le h
    intro w b
    rw [mode,norm_mul,norm_mul,norm_pow,Complex.norm_conj,norm_pow,b,one_pow,one_pow,
      mul_one,mul_one]
  have y : ‖if i = j then c else 0‖ ≤ ‖c‖ := by split <;> simp
  calc
    _ ≤ (‖c‖+‖c‖) * r^q :=
      mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add t y))
        (pow_nonneg (zero_le_one.trans p) _)
    _ ≤ (‖c‖+‖c‖) * r^(i+j) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (le_of_not_gt a))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

end
end MandelbrotArea.Periods.RadialSum
