module

public import MandelbrotArea.Binomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reversion of a cubic with a quadratic observable

Normalize the cubic to have linear coefficient one. Each Taylor
coefficient is then a sum of products of two binomial coefficients
and integer powers of the input parameters.
-/

open Filter Function
open scoped Topology Real

namespace MandelbrotArea.Reversion
noncomputable section

@[expose] public def part (x y : ℂ) (h n : ℕ) : ℂ :=
  if h ≤ n then trinomial x y n (n-h) else 0

@[expose] public def cubicCoeff (x y u v : ℂ) (n : ℕ) : ℂ :=
  (u * part x y 0 n + v * part x y 1 n) / (n+1:ℂ)

@[expose] public def kernel (x y : ℂ) (z : ℂ) : ℂ := 1 - z*(x+y*z)

public lemma kernel_a (x y : ℂ) : AnalyticAt ℂ (kernel x y) 0 := by
  unfold kernel
  fun_prop

public lemma kernel_u (x y : ℂ) : kernel x y 0 ≠ 0 := by simp [kernel]

public theorem cubic {H : ℂ → ℂ} {c x y u v : ℂ} (h : AnalyticAt ℂ H 0)
    (e : (fun z ↦ H (z * kernel x y z)) =ᶠ[𝓝 0] fun z ↦ c+u*z+(v/2)*z^2) (n : ℕ) :
    coeff H (n+1) = cubicCoeff x y u v n := by
  let w : ℂ → ℂ := fun z ↦ (kernel x y z)⁻¹^(n+1)
  have a : AnalyticAt ℂ w 0 := ((kernel_a x y).fun_inv (kernel_u x y)).fun_pow _
  have d : AnalyticAt ℂ (fun z ↦ z*w z) 0 := analyticAt_id.fun_mul a
  have t : (fun z ↦ deriv (fun z ↦ c+u*z+(v/2)*z^2) z * w z) =
      fun z ↦ u*w z + v*(z*w z) := by
    funext z
    rw [((((hasDerivAt_id' z).const_mul u).const_add c).fun_add
      ((hasDerivAt_pow 2 z).const_mul (v/2))).deriv]
    push_cast
    ring
  have i := invert (kernel_a x y) (kernel_u x y) h e n
  change _ = coeff (fun z ↦ deriv (fun z ↦ c+u*z+(v/2)*z^2) z * w z) n at i
  have v0 : coeff w n = part x y 0 n := by
    rw [part,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
    exact trinomial_eq x y n n
  have v1 : coeff (fun z ↦ z*w z) n = part x y 1 n := by
    cases n with
    | zero => simp [zero,part]
    | succ n =>
      rw [shift a,part,ite_eq_left (show 1 ≤ n+1 by omega),Nat.add_sub_cancel]
      exact trinomial_eq x y (n+1) n
  rw [t,coeff_add (analyticAt_const.fun_mul a) (analyticAt_const.fun_mul d),scale a,scale d,
    v0,v1] at i
  rw [cubicCoeff,eq_div_iff (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n),mul_comm,i]

end
end MandelbrotArea.Reversion
