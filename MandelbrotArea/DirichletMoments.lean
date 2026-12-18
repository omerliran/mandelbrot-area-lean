module

public import MandelbrotArea.RepresentationCounts
public import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Boundary singularities for polynomial Dirichlet series

Divergence of a logarithmic moment forces the corresponding signed
derivative along the real axis to tend to positive infinity. The
proof only needs finite subsums, even at the boundary.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section

open PolynomialGrid MvPolynomial

variable {ι : Type} {q : MvPolynomial ι ℤ}

open LSeries

@[expose] public def cost (q : MvPolynomial ι ℤ) (k : ℕ) (x : ℝ) (n : ℕ) :=
  Real.log (n:ℝ) ^ k * (fiber q n).ncard / (n:ℝ)^x

public lemma cost_unit (k n : ℕ) :
    cost q k 1 n = Real.log (n:ℝ)^k * (fiber q n).ncard / (n:ℝ) := by
  rw [cost,Real.rpow_one]

public lemma cost_nonneg (k : ℕ) (x : ℝ) (n : ℕ) : 0 ≤ cost q k x n :=
  div_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _) (Nat.cast_nonneg _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

public lemma continuous_cost (k n : ℕ) : ContinuousAt (fun x ↦ cost q k x n) 1 := by
  by_cases e : n = 0
  · subst n
    apply (show ContinuousAt (fun _ : ℝ ↦ (0:ℝ)) 1 from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with x hx
    simp [cost,Real.zero_rpow hx.ne']
  have a : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
  exact continuousAt_const.div (continuousAt_const.rpow continuousAt_id (Or.inl a.ne'))
    (Real.rpow_pos_of_pos a _).ne'

private lemma derive_coeff (a : ℕ → ℂ) (k n : ℕ) :
    logMul^[k] a n = Complex.log n ^ k * a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply',logMul,ih,pow_succ',mul_assoc]

public theorem cost_eq (k : ℕ) (x : ℝ) (h : 0 < x) (n : ℕ) :
    term (logMul^[k] (reps q)) x n = (cost q k x n : ℂ) := by
  by_cases e : n = 0
  · subst n
    simp [cost,Real.zero_rpow h.ne']
  rw [term_of_ne_zero e,derive_coeff,cost,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.natCast_log,Complex.ofReal_cpow (by positivity)]
  simp [reps]

namespace OnLattice

variable (h : OnLattice q)
include h

public lemma abscissa_le : abscissaOfAbsConv (reps q) ≤ 1 := by
  simpa using (h.dirichlet (s := 1) le_rfl).LSeriesSummable.abscissaOfAbsConv_le

omit h in
public theorem absolute_moment (k : ℕ) {x : ℝ} (p : 0 < x)
    (u : abscissaOfAbsConv (reps q) < x) : Summable (cost q k x) := by
  have m : LSeriesSummable (logMul^[k] (reps q)) x :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [abscissaOfAbsConv_logPowMul,
      Complex.ofReal_re])
  rw [← Complex.summable_ofReal]
  exact m.congr (cost_eq k x p)

public theorem abscissa {k : ℕ} (a : ¬Summable (cost q k 1)) :
    abscissaOfAbsConv (reps q) = 1 := by
  apply le_antisymm h.abscissa_le
  by_contra! e
  exact a (absolute_moment k zero_lt_one (by simpa))

end OnLattice

end
end MandelbrotArea.PositiveZeta
