module

public import MandelbrotArea.Reversion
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
Diagonals of two-variable analytic functions

Take coefficients first in the second variable. For analytic W,
the series z W(zs,z) has identically zero diagonal.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open Reversion
variable {f : ℂ → ℂ} {F G : ℂ → ℂ → ℂ}

@[expose] public def diag (F : ℂ → ℂ → ℂ) (n : ℕ) :=
  coeff (fun z ↦ coeff (F z) n) n

public lemma analytic_shift (h : AnalyticAt ℂ f 0) (z : ℂ) :
    AnalyticAt ℂ (fun s ↦ f (z*s)) 0 :=
  h.comp_of_eq (analyticAt_const.fun_mul analyticAt_id) (mul_zero z)

public lemma dilate (h : AnalyticAt ℂ f 0) (z : ℂ) (n : ℕ) :
    coeff (fun s ↦ f (z*s)) n = z^n * coeff f n := by
  induction n generalizing f with
  | zero => simp [zero]
  | succ n ih =>
    have a : AnalyticAt ℂ (fun s ↦ z * dslope f 0 (z*s)) 0 :=
      analyticAt_const.fun_mul (analytic_shift h.dslope _)
    have e : (fun s ↦ f (z*s)) =
        fun s ↦ f 0 + s * (z * dslope f 0 (z*s)) := by
      funext s
      have t := sub_smul_dslope f 0 (z*s)
      rw [sub_zero,smul_eq_mul] at t
      rw [← mul_assoc,mul_comm s,t,add_sub_cancel]
    rw [e,coeff_add analyticAt_const (show AnalyticAt ℂ (fun s ↦ s*(z * dslope f 0 (z*s))) 0 from analyticAt_id.fun_mul a),shift a,
      scale (analytic_shift h.dslope _),ih h.dslope,divided h]
    simp [coeff,iteratedDeriv_const,pow_succ',mul_assoc]

public lemma analytic_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ → ℂ} (h : AnalyticAt ℂ (uncurry F) (0,0)) (n : ℕ) :
    AnalyticAt ℂ (fun z ↦ coeff (F z) n) 0 := by
  have a (j : ℕ) : AnalyticAt ℂ
      (uncurry (fun z ↦ iteratedDeriv j (F z))) (0,0) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using h
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv2
  exact ((a n).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).div_const

public lemma diag_congr (h : uncurry F =ᶠ[𝓝 (0,0)] uncurry G) (n : ℕ) :
    diag F n = diag G n := by
  rw [EventuallyEq,nhds_prod_eq] at h
  exact coeff_congr (h.curry.mono (fun _ t ↦ coeff_congr t n)) n

public lemma slices {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ → ℂ} (h : AnalyticAt ℂ (uncurry F) (0,0)) :
    ∀ᶠ z in 𝓝 (0:E), AnalyticAt ℂ (F z) 0 := by
  have a : Tendsto (fun z : E ↦ (z,(0:ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [a.eventually h.eventually_analyticAt] with z hz
  exact hz.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

public theorem diag_add (h : AnalyticAt ℂ (uncurry F) (0,0))
    (t : AnalyticAt ℂ (uncurry G) (0,0)) (n : ℕ) :
    diag (fun z s ↦ F z s+G z s) n = diag F n + diag G n := by
  unfold diag
  rw [← coeff_add (analytic_coeff h n) (analytic_coeff t n)]
  apply coeff_congr
  filter_upwards [slices h,slices t] with z a b
  exact coeff_add a b _

public theorem above (h : AnalyticAt ℂ (uncurry F) (0,0)) (n : ℕ) :
    diag (fun z s ↦ z * F z (z*s)) n = 0 := by
  have y : (fun z ↦ coeff (fun s ↦ z * F z (z*s)) n) =ᶠ[𝓝 0]
      fun z ↦ z^(n+1) * coeff (F z) n := by
    filter_upwards [slices h] with z hz
    rw [scale (analytic_shift hz z),dilate hz,pow_succ',mul_assoc]
  rw [diag,coeff_congr y,coeff_shift (analytic_coeff h _) _ _,ite_eq_right (Nat.not_succ_le_self _)]

end
end MandelbrotArea.Diagonal
