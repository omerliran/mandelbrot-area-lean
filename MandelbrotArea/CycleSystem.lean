module

public import MandelbrotArea.CenterJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# The differential of the periodic point and multiplier equations

In variables (parameter, marked point) the derivative at a center
is triangular. Its determinant is exactly the orbit product.
-/

open Filter Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- The two equations at period n+1. -/
@[expose] public def cycleSystem (n : ℕ) (v : ℂ × ℂ) :=
  ((orbit v.1 v.2 (n+1)).1 - v.2,(orbit v.1 v.2 (n+1)).2)

public lemma orbit_from_zero (c : ℂ) (n : ℕ) :
    (orbit c 0 (n+1)).1 = critical n c ∧ (orbit c 0 (n+1)).2 = 0 := by
  refine ⟨(state _ _ _).1.trans (zero_start c n),?_⟩
  rw [← secant_diag,secant_shift]
  simp

public lemma cycleSystem_center {a : ℂ} {n : ℕ} (h : critical n a = 0) :
    cycleSystem n (a,0) = (0,0) := by
  simp [cycleSystem,(orbit_from_zero a n).1,(orbit_from_zero a n).2,h]

public theorem cycleSystem_analytic (n : ℕ) (v : ℂ × ℂ) : AnalyticAt ℂ (cycleSystem n) v := by
  have an (m : ℕ) :
      AnalyticAt ℂ (fun x : ℂ × ℂ ↦ (orbit x.1 x.2 m).1) v ∧
      AnalyticAt ℂ (fun x : ℂ × ℂ ↦ (orbit x.1 x.2 m).2) v := by
    induction m with
    | zero => exact ⟨analyticAt_snd,analyticAt_const⟩
    | succ k ih =>
      exact ⟨(ih.1.pow 2).add analyticAt_fst,(analyticAt_const.mul ih.1).mul ih.2⟩
  exact ((an (n+1)).1.sub analyticAt_snd).prod (an (n+1)).2

private lemma orbit_path {g p : ℂ → ℂ} {a u v : ℂ}
    (hg : g 0 = a) (hp : p 0 = 0) (dg : HasDerivAt g u 0) (dp : HasDerivAt p v 0) (n : ℕ) :
    HasDerivAt (fun t ↦ (orbit (g t) (p t) (n+1)).1) (deriv (critical n) a*u) 0 ∧
    HasDerivAt (fun t ↦ (orbit (g t) (p t) (n+1)).2) (2*dyn a n*v) 0 := by
  induction n with
  | zero =>
    constructor
    · refine ((dp.fun_pow 2).fun_add dg).congr_deriv ?_
      simp [hp,critical]
    · refine ((dp.const_mul 2).fun_mul (hasDerivAt_const (0:ℂ) (1:ℂ))).congr_deriv ?_
      simp [dyn,orbit]
  | succ n ih =>
    constructor
    · refine ((ih.1.fun_pow 2).fun_add dg).congr_deriv ?_
      simp only [hg,hp,(orbit_from_zero a n).1,param_succ,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      ring
    · refine ((ih.1.const_mul 2).fun_mul ih.2).congr_deriv ?_
      simp only [hg,hp,(orbit_from_zero a n).1,(orbit_from_zero a n).2,dyn_succ]
      ring

public theorem cycle_path {g p : ℂ → ℂ} {a u v : ℂ}
    (hg : g 0 = a) (hp : p 0 = 0) (dg : HasDerivAt g u 0) (dp : HasDerivAt p v 0) (n : ℕ) :
    HasDerivAt (fun t ↦ cycleSystem n (g t,p t)) (deriv (critical n) a*u-v, 2*dyn a n*v) 0 := by
  have h := orbit_path hg hp dg dp n
  exact (h.1.fun_sub dp).prodMk h.2

public theorem cycleSystem_deriv (a : ℂ) (n : ℕ) (v : ℂ × ℂ) :
    fderiv ℂ (cycleSystem n) (a,0) v =
      (deriv (critical n) a*v.1-v.2, 2*dyn a n*v.2) := by
  have d (u : ℂ) : HasDerivAt (fun t : ℂ ↦ t*u) u 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).mul_const u
  have g := (d v.1).const_add a
  have p := d v.2
  have diff := (cycleSystem_analytic n (a,0)).differentiableAt.hasFDerivAt
  have h := diff.comp_hasDerivAt_of_eq 0 (g.prodMk p) (by simp)
  exact h.unique (cycle_path (by simp) (by simp) g p n)

public theorem cycleSystem_bijective {a : ℂ} {n : ℕ} (h : critical n a = 0)
    (first : ∀ i < n, critical i a ≠ 0) :
    Function.Bijective (fderiv ℂ (cycleSystem n) (a,0)) := by
  have inj : Function.Injective (fderiv ℂ (cycleSystem n) (a,0)) := by
    intro x y e
    rw [cycleSystem_deriv,cycleSystem_deriv,Prod.mk.injEq] at e
    have s := mul_left_cancel₀ (mul_ne_zero two_ne_zero (dyn_before_return first)) e.2
    have t := e.1
    rw [s] at t
    exact Prod.ext (mul_left_cancel₀ (center_simple h) (sub_left_inj.mp t)) s
  exact ⟨inj,(LinearMap.injective_iff_surjective
    (f := (fderiv ℂ (cycleSystem n) (a,0)).toLinearMap)).mp inj⟩

end
end MandelbrotArea.Periods
