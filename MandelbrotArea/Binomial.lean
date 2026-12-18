module

public import MandelbrotArea.Reversion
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
# Finite coefficient extraction

Composition and binomial identities used to convert reversion into
finite sums, with no assumptions on radii beyond analyticity at zero.
-/

open Filter Function Finset
open scoped Topology Real

namespace MandelbrotArea.Reversion
noncomputable section

public theorem composition {A H g : ℂ → ℂ} (a : AnalyticAt ℂ A 0) (h : AnalyticAt ℂ H 0)
    (p : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z ↦ A z * H (z * g z)) n =
      ∑ i ∈ range (n+1), coeff H i * coeff (fun z ↦ A z * g z^i) (n-i) := by
  induction n generalizing A H with
  | zero => simp [zero,mul_comm]
  | succ n ih =>
    let K := dslope H 0
    have d : AnalyticAt ℂ (fun z ↦ A z*g z*K (z*g z)) 0 :=
      (a.fun_mul p).fun_mul (h.dslope.comp_of_eq
        (show AnalyticAt ℂ (fun z ↦ z*g z) 0 from analyticAt_id.fun_mul p) (by simp))
    have e : (fun z ↦ A z * H (z*g z)) =
        fun z ↦ H 0 * A z + z * (A z*g z*K (z*g z)) := by
      funext z
      have s := sub_smul_dslope H 0 (z*g z)
      rw [sub_zero,smul_eq_mul] at s
      unfold K
      linear_combination -A z * s
    rw [e,coeff_add (analyticAt_const.fun_mul a)
      (show AnalyticAt ℂ (fun z ↦ z * (A z*g z*K (z*g z))) 0 from analyticAt_id.fun_mul d),
      scale a,shift d,ih (a.fun_mul p) (show AnalyticAt ℂ K 0 from h.dslope),
      sum_range_succ' _ (n+1),add_comm]
    simp only [K,divided h,Nat.add_sub_add_right,Nat.sub_zero,zero,pow_zero,mul_one,
      pow_succ',← mul_assoc]

public lemma affine (x y : ℂ) (k n : ℕ) :
    coeff (fun z ↦ (x + y*z)^k) n = k.choose n * x^(k-n) * y^n := by
  let b := fun (i : ℕ) (z : ℂ) ↦ (k.choose i : ℂ) * x^(k-i) * y^i * z^i
  have e : (fun z ↦ (x + y*z)^k) = (fun z ↦ ∑ i ∈ range (k+1), b i z) := by
    funext z
    rw [add_comm,add_pow]
    apply sum_congr rfl
    intro i _
    rw [mul_pow]
    unfold b
    ring
  have t (i : ℕ) : coeff (b i) n = if n = i then k.choose i * x^(k-i) * y^i else 0 := by
    unfold b
    rw [scale (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z^i) 0),coeff,iteratedDeriv_fun_pow_zero]
    split
    · subst i
      rw [div_self (by exact_mod_cast (Nat.factorial_pos n).ne'),mul_one]
    · simp
  have f (i : ℕ) (_ : i ∈ range (k+1)) : ContDiffAt ℂ n (b i) 0 := by
    unfold b
    fun_prop
  rw [e,coeff,iteratedDeriv_fun_sum f,div_eq_mul_inv,sum_mul]
  simp_rw [← div_eq_mul_inv]
  change ∑ i ∈ range (k+1), coeff (b i) n = _
  simp_rw [t]
  by_cases l : n ≤ k
  · simp [l]
  · simp [l,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge l)]

public lemma binomial (r n : ℕ) :
    coeff (fun z : ℂ ↦ (1-z)⁻¹^(r+1)) n = (r+n).choose n := by
  induction n generalizing r with
  | zero => simp [zero]
  | succ n ih =>
    have a : AnalyticAt ℂ (fun z : ℂ ↦ (1-z)⁻¹) 0 :=
      (show AnalyticAt ℂ (fun z : ℂ ↦ 1-z) 0 by fun_prop).fun_inv (by norm_num)
    have e : deriv (fun z : ℂ ↦ (1-z)⁻¹^(r+1)) =ᶠ[𝓝 0]
        fun z ↦ (r+1:ℂ) * (1-z)⁻¹^(r+1+1) := by
      filter_upwards [((continuous_const.sub continuous_id').continuousAt
        (x := (0:ℂ))).eventually_ne (by norm_num : (1:ℂ)-0 ≠ 0)] with z hz
      rw [((((hasDerivAt_id' z).const_sub 1).fun_inv hz).fun_pow (r+1)).deriv]
      simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
      change 1-z ≠ (0:ℂ) at hz
      field_simp
    have v := coeff_congr e n
    rw [diff,scale (a.fun_pow _),ih] at v
    apply mul_left_cancel₀ (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    rw [v, mul_comm ((n:ℂ)+1),mul_comm ((r:ℂ)+1)]
    exact_mod_cast (show (r+1+n).choose n*(r+1) = (r+(n+1)).choose (n+1)*(n+1) by
      rw [Nat.choose_succ_right_eq,show r+1+n = r+(n+1) by omega,show r+(n+1)-n = r+1 by omega])

/-- A weighted binomial sum. The coefficient is zero when n-i > i. -/
@[expose] public def trinomial (x y : ℂ) (r n : ℕ) : ℂ :=
  ∑ i ∈ range (n+1), ((r+i).choose i : ℂ) *
    (i.choose (n-i) * x^(i-(n-i)) * y^(n-i))

public theorem trinomial_eq (x y : ℂ) (r n : ℕ) :
    coeff (fun z ↦ (1-z*(x+y*z))⁻¹^(r+1)) n = trinomial x y r n := by
  have a : AnalyticAt ℂ (fun z : ℂ ↦ (1-z)⁻¹) 0 :=
    (show AnalyticAt ℂ (fun z : ℂ ↦ 1-z) 0 by fun_prop).fun_inv (by norm_num)
  have d := composition (A := fun _ ↦ 1) analyticAt_const (a.fun_pow (r+1))
    (show AnalyticAt ℂ (fun z ↦ x+y*z) 0 by fun_prop) n
  simp only [one_mul,binomial,affine] at d
  exact d

end
end MandelbrotArea.Reversion
