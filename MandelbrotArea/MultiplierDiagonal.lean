module

public import MandelbrotArea.OrbitPolynomials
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
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
The two rational diagonals at an arbitrary center

Uniformization supplies the analytic germ and transversality supplies
the invertible change of parameter. No branch choice enters the two
rational expressions themselves.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open Periods
namespace Orbit

variable {a : ℂ} {n : ℕ} {t p g : ℂ → ℂ}

public theorem normalized (h : critical n a = 0) (d : ∀ i < n, critical i a ≠ 0)
    (p0 : p 0 = 0) (pa : AnalyticAt ℂ p 0)
    (ag : AnalyticAt ℂ g 0) (ga : g 0 = a)
    (e : ∀ᶠ x in 𝓝 0, cycleSystem n (a+x,p x) = (0,t x) ∧ g (t x) = a+x) :
    ∃ τ, Inverse (C a n) (Φ a n) τ g := by
  let τ := fun x ↦ dslope p 0 x - deriv (critical n) a
  have u : AnalyticAt ℂ τ 0 := pa.dslope.fun_sub analyticAt_const
  have y (x) : p x = x * (deriv (critical n) a+τ x) := by
    have b := sub_smul_dslope p 0 x
    rw [p0,sub_zero,sub_zero,smul_eq_mul] at b
    rw [← b]
    unfold τ
    ring
  have z : ∀ᶠ x in 𝓝 0, x*(x*C a n x (τ x)-τ x) = 0 ∧ x*Φ a n x (τ x) = t x := by
    filter_upwards [e] with x hx
    have r := hx.1
    rwa [y,equations h,Prod.mk.injEq] at r
  obtain ⟨b,l⟩ := polynomials h
  refine ⟨τ,⟨b,u,?_⟩,l,nonzero h d,ag,?_⟩
  · have w : AnalyticAt ℂ (fun x ↦ x*C a n x (τ x)) 0 :=
      analyticAt_id.fun_mul (b.along u)
    refine (u.frequently_eq_iff_eventually_eq w).mp (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds z] with x nx w
    exact (sub_eq_zero.mp ((mul_eq_zero.mp w.1).resolve_left nx)).symm
  · filter_upwards [e,z] with x hx q
    rw [q.2,hx.2,ga]

public theorem inverse (h : critical n a = 0) (d : ∀ i < n, critical i a ≠ 0)
    (B : Branch a n 1) : ∃ τ, Inverse (C a n) (Φ a n) τ B.g := by
  have g := B.analytic 0 (mem_ball_self one_pos)
  obtain ⟨r,ar,r0,_,e⟩ := NeutralCycle.scalar g B.center
    (right_ne_zero_of_mul_eq_one B.derivative)
  let t (x : ℂ) := r (a+x)
  have z : t 0 = 0 := by simp only [t,add_zero,r0]
  have j : AnalyticAt ℂ (fun x : ℂ ↦ a+x) 0 := analyticAt_const.fun_add analyticAt_id
  have u : AnalyticAt ℂ t 0 := ar.comp_of_eq j (add_zero _)
  have v : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [z] using u.continuousAt.tendsto
  have l : Tendsto (fun x : ℂ ↦ a+x) (𝓝 0) (𝓝 a) := by simpa using j.continuousAt.tendsto
  refine normalized (t:=t) (p:=B.p ∘ t) h d (by rw [comp_apply,z,B.marked])
    ((B.cycle 0 (mem_ball_self one_pos)).comp_of_eq u z) g B.center ?_
  filter_upwards [v.eventually (ball_mem_nhds 0 one_pos),l.eventually e] with x hx w
  have y : B.g (t x) = a+x := w
  have s := B.equation _ hx
  rw [y] at s
  exact ⟨s,y⟩

end Orbit

@[expose] public def derivativeAt (a : ↑centers) :=
  derivativeKernel (Orbit.C a (index a)) (Orbit.Φ a (index a))

@[expose] public def valueAt (a : ↑centers) :=
  valueKernel (Orbit.C a (index a)) (Orbit.Φ a (index a))

public theorem coefficient_pair (a : ↑centers) (n : ℕ) :
    diagonal (derivativeAt a) n = ((n:ℂ)+1)*coefficient a (n+1) ∧
    diagonal (valueAt a) n = coefficient a (n+1) := by
  obtain ⟨_,l⟩ := Orbit.inverse (index_spec a).1 (index_spec a).2 (inverseBranch a)
  exact ⟨l.derivative n,l.shifted n⟩

end
end MandelbrotArea.Diagonal
