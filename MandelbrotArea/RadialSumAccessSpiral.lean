module

public import MandelbrotArea.RadialSumAccessSteps
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From compatible changes of logarithm to a periodic angle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

public lemma power_real (a : 1 < n) (b : 0 < t) (p : t^n = t) : t = 1 := by
  have h : t^(n-1) = 1 := by
    apply mul_right_cancel₀ b.ne'
    rw [← pow_succ,Nat.sub_add_cancel (by omega),p,one_mul]
  exact (pow_eq_one_iff_of_nonneg b.le (by omega : n-1 ≠ 0)).mp h

/-- Rigidity of a chain of compatible roots at two successive levels. -/
public lemma spiral {W : ℕ → ℂ} {A : ℂ} (h : 1 < n) (l : 0 < ‖W 0‖)
    (r : ‖W 0‖ < 1) (e : W 1 ^ n = W 0)
    (s : ∀ i, W (i+1) = W i * Complex.exp (A/(n:ℂ)^i)) :
    ∃ w B : ℂ, ‖w‖ = 1 ∧ w ^ n = w ∧ 0 < B.re ∧
      ∀ i, W i = w * Complex.exp (-B/(n:ℂ)^i) := by
  let B := (n:ℂ)*A/((n:ℂ)-1)
  let w := W 0 * Complex.exp B
  have v : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have m : (n:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  have t (i : ℕ) : W i = w * Complex.exp (-B/(n:ℂ)^i) := by
    induction i with
    | zero => simp [w,mul_assoc,← Complex.exp_add]
    | succ i ih =>
      rw [s i,ih,mul_assoc,← Complex.exp_add,pow_succ]
      congr 2
      unfold B
      field_simp
      ring
  have k : w ^ n = w := by
    rw [t 1,t 0,pow_one,pow_zero,div_one,mul_pow,← Complex.exp_nat_mul,
      mul_div_cancel₀ _ v] at e
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) e
  have u : 0 < ‖w‖ := norm_pos_iff.mpr (mul_ne_zero (norm_pos_iff.mp l) (Complex.exp_ne_zero _))
  have b := power_real h u (by rw [← norm_pow,k])
  refine ⟨w,B,b,k,?_,t⟩
  rw [t 0,norm_mul,b,one_mul,pow_zero,div_one,Complex.norm_exp,Complex.neg_re,
    Real.exp_lt_one_iff,neg_lt_zero] at r
  exact r

end Access

end
end MandelbrotArea.Periods.Renorm
