module

public import MandelbrotArea.PerturbRegular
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
# Nonsingularity of a periodic point and multiplier system
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

@[expose] public def residual (F : ℂ × ℂ → ℂ) (k : ℕ) (z : ℂ × ℂ) :=
  turn F k z.1 z.2 - z.2

@[expose] public def equations (F : ℂ × ℂ → ℂ) (k : ℕ) (z : ℂ × ℂ) :=
  (residual F k z,mult F k z.1 z.2)

public lemma Confined.residual (h : Confined F a x) (k : ℕ) :
    AnalyticAt ℂ (residual F k) (a,x) := (h.analytic k).sub analyticAt_snd

public lemma Confined.regular (h : Confined F a x) (d : ‖mult F k a x‖ < 1) :
    deriv (fun y ↦ Perturbation.residual F k (a,y)) x ≠ 0 := by
  have j : HasDerivAt (fun y ↦ Perturbation.residual F k (a,y)) (mult F k a x - 1) x :=
    (h.slice k).differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id' _)
  rw [j.deriv]
  exact sub_ne_zero.mpr (fun e ↦ d.ne (by rw [e,norm_one]))

public lemma jacobian (p : AnalyticAt ℂ F (a,x)) (q : AnalyticAt ℂ G (a,x))
    (d : deriv (fun t ↦ F (a,t)) x ≠ 0)
    (h : AnalyticAt ℂ f a) (e : f a = x) (v : ∀ᶠ s in 𝓝 a, F (s,f s) = 0)
    (j : deriv (fun s ↦ G (s,f s)) a ≠ 0) :
    Bijective (fderiv ℂ (fun z ↦ (F z,G z)) (a,x)) := by
  let L := fderiv ℂ (fun z ↦ (F z,G z)) (a,x)
  have eq (u : ℂ × ℂ) : L u = (fderiv ℂ F (a,x) u,fderiv ℂ G (a,x) u) := by
    rw [show L = _ from (p.differentiableAt.hasFDerivAt.prodMk
      q.differentiableAt.hasFDerivAt).fderiv]
    rfl
  have b := along p (hasDerivAt_id' a) h.differentiableAt.hasDerivAt rfl e
  have t := (b.congr_of_eventuallyEq (show (fun _ ↦ (0:ℂ)) =ᶠ[𝓝 a]
    (fun s ↦ F (s,f s)) from EventuallyEq.symm v)).unique (hasDerivAt_const a (0:ℂ))
  have w := (along q (hasDerivAt_id' a) h.differentiableAt.hasDerivAt rfl e).deriv
  rw [w] at j
  have ker (z : ℂ × ℂ) (l : L z = 0) : z = 0 := by
    obtain ⟨u,r⟩ := z
    rw [eq,Prod.ext_iff] at l
    have k : fderiv ℂ F (a,x) (u,r) = 0 := l.1
    have y : fderiv ℂ F (a,x) (0,r-u*deriv f a) = 0 := by
      rw [show ((0:ℂ),r-u*deriv f a) = (u,r) - u • ((1:ℂ),deriv f a) by
        ext <;> simp, map_sub,map_smul,k,t,smul_zero,sub_zero]
    rw [vertical p] at y
    have s := sub_eq_zero.mp ((mul_eq_zero.mp y).resolve_left d)
    have g : fderiv ℂ G (a,x) (u,r) = 0 := l.2
    rw [show (u,r) = u • ((1:ℂ),deriv f a) by simp [s],map_smul,smul_eq_mul] at g
    have m := (mul_eq_zero.mp g).resolve_right j
    simp [s,m]
  have inj : Injective L := fun z w e ↦
    sub_eq_zero.mp (ker (z-w) (by rw [map_sub,e,sub_self]))
  exact ⟨inj,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp inj⟩

public theorem Inside.bijective (h : Inside F k a x) :
    Bijective (fderiv ℂ (equations F k) (a,x)) := by
  obtain ⟨f,w,e⟩ := h.continuation
  exact jacobian (h.residual k) (h.toConfined.weight k) (h.regular h.attracting)
    w.analytic e (w.fixes.mono fun _ v ↦ sub_eq_zero.mpr v) w.regular

end
end MandelbrotArea.Periods.Perturbation
