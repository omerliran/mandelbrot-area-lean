module

public import MandelbrotArea.Taylor
public import Ray.Analytic.Analytic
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
# Analytic Lagrange–Bürmann inversion

At the origin the rule for changing a coefficient by the substitution
z ↦ z φ(z) follows by induction on its index. The constant term of the
test function drops out by an Euler derivative identity.
-/

open Filter Function
open scoped Topology Real

namespace MandelbrotArea.Reversion
noncomputable section

variable {H φ : ℂ → ℂ}

public lemma zero (f : ℂ → ℂ) : coeff f 0 = f 0 := by
  simp [coeff]

public lemma scale (h : AnalyticAt ℂ H 0) (c : ℂ) (n : ℕ) :
    coeff (fun z ↦ c * H z) n = c * coeff H n := by
  rw [coeff,coeff,iteratedDeriv_const_mul c h.contDiffAt,mul_div_assoc]

public lemma diff (H : ℂ → ℂ) (n : ℕ) :
    coeff (deriv H) n = (n+1:ℂ)*coeff H (n+1) := by
  rw [coeff,coeff,iteratedDeriv_succ',Nat.factorial_succ]
  push_cast
  have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

public lemma shift (h : AnalyticAt ℂ H 0) (n : ℕ) :
    coeff (fun z ↦ z*H z) (n+1) = coeff H n := by
  simpa using coeff_shift h 1 (n+1)

public lemma divided (h : AnalyticAt ℂ H 0) (n : ℕ) :
    coeff (dslope H 0) n = coeff H (n+1) := by
  have e : H = fun z ↦ H 0 + z * dslope H 0 z := by
    funext z
    have t := sub_smul_dslope H 0 z
    rw [sub_zero,smul_eq_mul] at t
    rw [t,add_sub_cancel]
  conv_rhs => rw [e]
  rw [coeff_add analyticAt_const ((show AnalyticAt ℂ (fun z : ℂ ↦ z) 0 from analyticAt_id).fun_mul (h.dslope (c := 0))),shift h.dslope]
  simp [coeff,iteratedDeriv_const]

variable (p : AnalyticAt ℂ φ 0) (u : φ 0 ≠ 0)

include p u in
private lemma kills (n : ℕ) :
    coeff (fun z ↦ deriv (fun w ↦ w * φ w) z * (φ z)⁻¹^(n+1+1)) (n+1) = 0 := by
  let a := fun z ↦ (φ z)⁻¹^(n+1)
  have ha : AnalyticAt ℂ a 0 := (p.fun_inv u).fun_pow _
  have b : AnalyticAt ℂ (fun z ↦ z * deriv a z) 0 := analyticAt_id.fun_mul ha.deriv
  have k : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have e : (fun z ↦ deriv (fun w ↦ w * φ w) z * (φ z)⁻¹^(n+1+1)) =ᶠ[𝓝 0]
      fun z ↦ a z + (-((n:ℂ)+1)⁻¹) * (z * deriv a z) := by
    filter_upwards [p.eventually_analyticAt, p.continuousAt.eventually_ne u] with z hz uz
    have d := hz.differentiableAt.hasDerivAt
    have e := ((d.fun_inv uz).fun_pow (n+1)).deriv
    rw [((hasDerivAt_id' z).fun_mul d).deriv]
    unfold a
    rw [e]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    field_simp
  rw [coeff_congr e,coeff_add ha (analyticAt_const.fun_mul b),scale b,shift ha.deriv,diff]
  field_simp
  ring

include p u

public theorem change (h : AnalyticAt ℂ H 0) (n : ℕ) :
    coeff (fun z ↦ H (z*φ z) * (deriv (fun w ↦ w * φ w) z * (φ z)⁻¹^(n+1))) n =
      coeff H n := by
  let f := fun z ↦ z * φ z
  have a : AnalyticAt ℂ f 0 := analyticAt_id.fun_mul p
  have a0 : f 0 = 0 := by simp [f]
  let J := fun (m : ℕ) z ↦ deriv f z * (φ z)⁻¹^(m+1)
  have b (m : ℕ) : AnalyticAt ℂ (J m) 0 := a.deriv.fun_mul ((p.fun_inv u).fun_pow _)
  change coeff (fun z ↦ H (f z) * J n z) n = _
  induction n generalizing H with
  | zero =>
    rw [zero,zero,a0]
    unfold J f
    rw [((hasDerivAt_id' _).fun_mul p.differentiableAt.hasDerivAt).deriv]
    simp [u]
  | succ n ih =>
    let g := dslope H 0
    have d : AnalyticAt ℂ (fun z ↦ g (f z) * J n z) 0 :=
      (h.dslope.comp_of_eq a a0).fun_mul (b n)
    have e : (fun z ↦ H (f z) * J (n+1) z) =ᶠ[𝓝 0]
        fun z ↦ H 0 * J (n+1) z + z * (g (f z) * J n z) := by
      filter_upwards [p.continuousAt.eventually_ne u] with z hz
      have t := sub_smul_dslope H 0 (f z)
      rw [sub_zero,smul_eq_mul] at t
      have v : H (f z) = H 0 + (z*φ z) * g (f z) := by
        change H (f z) = H 0 + f z * dslope H 0 (f z)
        rw [t,add_sub_cancel]
      rw [v]
      unfold J
      rw [pow_succ _ (n+1)]
      field_simp
    have k : coeff (J (n+1)) (n+1) = 0 := kills p u n
    have i : coeff (fun z ↦ g (f z)*J n z) n = coeff g n := ih h.dslope
    rw [coeff_congr e,coeff_add (analyticAt_const.fun_mul (b _))
      (show AnalyticAt ℂ (fun z ↦ z * (g (f z) * J n z)) 0 from analyticAt_id.fun_mul d),
      scale (b _),k,mul_zero,zero_add,shift d,i,divided h]

/-- Lagrange–Bürmann inversion in composition form. -/
public theorem invert {G : ℂ → ℂ} (h : AnalyticAt ℂ H 0)
    (e : (fun z ↦ H (z*φ z)) =ᶠ[𝓝 0] G) (n : ℕ) :
    (n+1:ℂ)*coeff H (n+1) = coeff (fun z ↦ deriv G z * (φ z)⁻¹^(n+1)) n := by
  rw [← diff,← change p u h.deriv]
  apply coeff_congr
  have a : AnalyticAt ℂ (fun z ↦ z * φ z) 0 := analyticAt_id.fun_mul p
  have t : Tendsto (fun z ↦ z * φ z) (𝓝 0) (𝓝 0) := by
    simpa using a.continuousAt.tendsto
  filter_upwards [e.deriv,a.eventually_analyticAt,t.eventually h.eventually_analyticAt]
    with z eq az hz
  have d : deriv (fun x ↦ H (x*φ x)) z = deriv H (z*φ z) * deriv (fun x ↦ x*φ x) z :=
    (hz.differentiableAt.hasDerivAt.comp z az.differentiableAt.hasDerivAt).deriv
  rw [← eq,d,mul_assoc]

end
end MandelbrotArea.Reversion
