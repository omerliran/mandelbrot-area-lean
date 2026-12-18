module

public import MandelbrotArea.DiagonalJets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
A geometric factor invisible on the diagonal

At degree n in s, the coefficient of R(zs)/(1-s H(zs)) is a
polynomial of degree at most n in z. Its leading coefficient is the
ordinary coefficient of R, independently of H.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open Reversion
variable {R H : ℂ → ℂ}

@[expose] public def kernel (R H : ℂ → ℂ) (z s : ℂ) :=
  R (z*s) / (1-s*H (z*s))

public lemma kernel_analytic (h : AnalyticAt ℂ R 0) (t : AnalyticAt ℂ H 0) :
    AnalyticAt ℂ (uncurry (kernel R H)) (0,0) := by
  have a : AnalyticAt ℂ (fun u : ℂ × ℂ ↦ u.1*u.2) (0,0) :=
    analyticAt_fst.fun_mul analyticAt_snd
  have r := h.comp_of_eq a (zero_mul _)
  have w := t.comp_of_eq a (zero_mul _)
  exact r.fun_div (analyticAt_const.fun_sub (analyticAt_snd.fun_mul w)) (by simp)

public lemma kernel_step (h : AnalyticAt ℂ R 0) (t : AnalyticAt ℂ H 0) (n : ℕ) (z : ℂ) :
    coeff (kernel R H z) (n+1) =
      z^(n+1)*coeff R (n+1) + coeff (kernel (R*H) H z) n := by
  have a := analytic_shift h z
  have b := analytic_shift t z
  have u : AnalyticAt ℂ (fun s ↦ 1-s*H (z*s)) 0 :=
    analyticAt_const.fun_sub (analyticAt_id.fun_mul b)
  have v : 1-0*H (z*0) ≠ 0 := by simp
  have w : AnalyticAt ℂ (kernel (R*H) H z) 0 := (a.fun_mul b).fun_div u v
  have e : kernel R H z =ᶠ[𝓝 0]
      fun s ↦ R (z*s) + s * kernel (R*H) H z s := by
    filter_upwards [u.continuousAt.eventually_ne v] with s hs
    simp only [kernel,Pi.mul_apply]
    field_simp
    ring
  rw [coeff_congr e,coeff_add a (show AnalyticAt ℂ (fun s ↦ s*kernel (R*H) H z s) 0 from
    analyticAt_id.fun_mul w),dilate h,shift w]

public lemma monomial (c : ℂ) (n j : ℕ) :
    coeff (fun z ↦ z^n * c) j = if j=n then c else 0 := by
  have y : coeff (fun _ ↦ c) (0:ℕ) = c := zero _
  rw [coeff_shift analyticAt_const]
  rcases lt_trichotomy j n with v|rfl|v
  · simp [v.not_ge,v.ne]
  · simp [y]
  · rw [ite_eq_left v.le,ite_eq_right v.ne']
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt v).ne'
    simp [e,coeff,iteratedDeriv_const]

public lemma leading (h : AnalyticAt ℂ R 0) (t : AnalyticAt ℂ H 0)
    (n j : ℕ) (l : n ≤ j) :
    coeff (fun z ↦ coeff (kernel R H z) n) j =
      if j=n then coeff R n else 0 := by
  induction n generalizing R with
  | zero =>
    have e : (fun z ↦ coeff (kernel R H z) 0) = fun z : ℂ ↦ z^0 * coeff R 0 := by
      funext z
      rw [zero,zero]
      simp [kernel]
    rw [e,monomial]
  | succ n ih =>
    simp_rw [kernel_step h t]
    have a : AnalyticAt ℂ (fun z ↦ z^(n+1)*coeff R (n+1)) 0 :=
      (analyticAt_id.fun_pow _).fun_mul analyticAt_const
    rw [coeff_add a (analytic_coeff (kernel_analytic (h.mul t) t) n),monomial,
      ih (h.mul t) (Nat.le_of_succ_le l),ite_eq_right (by omega : j ≠ n),add_zero]

public theorem diag_kernel (h : AnalyticAt ℂ R 0) (t : AnalyticAt ℂ H 0) (n : ℕ) :
    diag (kernel R H) n = coeff R n := by
  rw [diag,leading h t n n le_rfl,ite_eq_left rfl]

end
end MandelbrotArea.Diagonal
