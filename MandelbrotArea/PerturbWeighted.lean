module

public import MandelbrotArea.PerturbLacunary
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sufficient criterion for approximation in the Lipschitz norm
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

variable {T U : Set ℂ} {Q A D : ℂ → ℂ}

public lemma Weight.approx (h : Weight S Q) (g : Gap Q S S)
    (o : 0 ∈ S) (z : Q 0 = 0) (v : V 0 = 0) (a : AnalyticOnNhd ℂ P univ)
    (e : ∀ x ∈ S, Q x = 0 → V x = P x)
    (t : ∀ r : ℝ, 0 < r → {x | x ∈ S ∧ r*‖Q x‖ < ‖V x-P x‖}.Finite) :
    Approximable S V := by
  classical
  intro ε l
  obtain ⟨K,k,d⟩ := g
  let r := ε/(4*K)
  have u : 0 < r := by unfold r;positivity
  let T := {x | x ∈ S ∧ r*‖Q x‖ < ‖V x-P x‖}
  have n (x) (hx : x ∈ T) : Q x ≠ 0 := by
    intro y
    have b := hx.2
    rw [y,e _ hx.1 y,sub_self,norm_zero,mul_zero] at b
    exact lt_irrefl _ b
  obtain ⟨W,w,f⟩ := h.finite (t r u) n (V-P) u
  have b (x) (hx : x ∈ S) : ‖(V-(P+W)) x‖ ≤ 2*r*‖Q x‖ := by
    have j := f x hx
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [← sub_sub]
    by_cases q : x ∈ T
    · rw [indicator_of_mem q,Pi.sub_apply] at j
      linarith only [j,mul_nonneg u.le (norm_nonneg (Q x))]
    · rw [indicator_of_notMem q,zero_sub,norm_neg] at j
      have m : ‖V x-P x‖ ≤ r*‖Q x‖ := le_of_not_gt (fun y ↦ q ⟨hx,y⟩)
      exact (norm_sub_le _ _).trans (by linarith only [j,m])
  refine ⟨P+W,a.add w,?_,?_⟩
  · have j := b _ o
    rw [Pi.sub_apply,v,zero_sub,norm_neg,z,norm_zero,mul_zero] at j
    exact norm_le_zero_iff.mp j
  intro x hx y hy
  by_cases p : x = y
  · rw [p,sub_self,sub_self,norm_zero,mul_zero]
  have c (x) (hx : x ∈ S) (y) (hy : y ∈ S) (q : x ≠ y) :
      ‖(V-(P+W)) x‖ ≤ ε/2 * ‖x-y‖ := by
    have m := mul_le_mul_of_nonneg_left (d _ hx _ hy q) (show 0 ≤ 2*r by positivity)
    refine (b x hx).trans (m.trans_eq ?_)
    unfold r;field_simp;ring
  have i := c y hy x hx (Ne.symm p)
  rw [norm_sub_rev y x] at i
  exact (norm_sub_le _ _).trans (by linarith only [i,c x hx y hy p])

variable {X : ℕ → ℂ}

public lemma Approach.divided (b : Approach X a) (q : AnalyticAt ℂ Q a) :
    Tendsto (fun n ↦ (Q (X n)-Q a)/(X n-a)) atTop (𝓝 (deriv Q a)) := by
  have t : Tendsto X atTop (𝓝[≠] a) := tendsto_nhdsWithin_iff.mpr
    ⟨b.limit,Eventually.of_forall b.miss⟩
  simpa only [Function.comp_def,slope_def_field] using
    q.differentiableAt.hasDerivAt.tendsto_slope.comp t

public lemma Approach.relative (b : Approach X a)
    (h : AnalyticAt ℂ P a) (q : AnalyticAt ℂ Q a) (z : Q a = 0)
    (u : deriv Q a ≠ 0)
    (t : Tendsto (fun n ↦ (V (X n)-P a)/(X n-a)) atTop (𝓝 (deriv P a)))
    (l : 0 < ε) :
    ∀ᶠ n in atTop, ‖V (X n)-P (X n)‖ ≤ ε*‖Q (X n)‖ := by
  have d := ((t.sub (b.divided h)).div (b.divided q) u).norm
  simp only [sub_self,zero_div,norm_zero,z,sub_zero,← sub_div,sub_sub_sub_cancel_right] at d
  filter_upwards [d.eventually_lt_const l,(b.divided q).eventually_ne u] with n v e
  have k := sub_ne_zero.mpr (b.miss n)
  rw [z,sub_zero] at e
  have j := left_ne_zero_of_mul (show Q (X n) * (X n-a)⁻¹ ≠ 0 by rw [← div_eq_mul_inv];exact e)
  simp only [Pi.div_apply] at v
  rw [div_div_div_cancel_right₀ k,norm_div] at v
  exact ((div_lt_iff₀ (norm_pos_iff.mpr j)).mp v).le

end
end MandelbrotArea.Periods.Perturbation
