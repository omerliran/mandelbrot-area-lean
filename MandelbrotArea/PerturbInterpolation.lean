module

public import MandelbrotArea.PerturbObstruction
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
# Entire functions with prescribed values and first derivatives on a finite set
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

variable {T U : Set ℂ} {Q A D : ℂ → ℂ}

public structure Simple (T : Set ℂ) (Q : ℂ → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ Q univ
  zero : ∀ x, Q x = 0 ↔ x ∈ T
  deriv : ∀ x ∈ T, _root_.deriv Q x ≠ 0

public lemma vanisher (t : T.Finite) : ∃ Q, Simple T Q := by
  induction T, t using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ 1,analyticOnNhd_const,by simp,by simp⟩
  | @insert a T ha t ih =>
    obtain ⟨Q,q⟩ := ih
    let P : ℂ → ℂ := fun x ↦ (x-a)*Q x
    refine ⟨P,⟨fun _ hx ↦ (analyticAt_id.sub analyticAt_const).mul (q.ana _ hx),?_,?_⟩⟩
    · intro x
      unfold P
      rw [mul_eq_zero,sub_eq_zero,q.zero,mem_insert_iff]
    intro x hx
    have e : deriv P x = Q x + (x-a)*deriv Q x := by
      have k := ((hasDerivAt_id' x).sub_const a).fun_mul
        (q.ana x (mem_univ _)).differentiableAt.hasDerivAt
      simpa only [P,one_mul] using k.deriv
    rw [e]
    rcases mem_insert_iff.mp hx with h|h
    · subst x
      simp [q.zero,ha]
    · rw [(q.zero _).mpr h,zero_add]
      exact mul_ne_zero (sub_ne_zero.mpr (fun e ↦ ha (e ▸ h))) (q.deriv _ h)

public lemma interpolate (t : T.Finite) (A D : ℂ → ℂ) :
    ∃ P, AnalyticOnNhd ℂ P univ ∧ EqOn P A T ∧ EqOn (deriv P) D T := by
  induction T, t using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ 0,analyticOnNhd_const,fun _ h ↦ h.elim,fun _ h ↦ h.elim⟩
  | @insert a T ha t ih =>
    obtain ⟨P,h,p,d⟩ := ih
    obtain ⟨Q,q⟩ := vanisher t
    have z := pow_ne_zero 2 (mt (q.zero a).mp ha)
    let c := (A a-P a)/Q a^2
    let b := (D a-deriv P a-2*Q a*deriv Q a*c)/Q a^2
    let B := fun x ↦ c+b*(x-a)
    let R := fun x ↦ P x + Q x^2*B x
    have u (x) : HasDerivAt B b x := by
      simpa only [B,mul_one] using
        ((((hasDerivAt_id' x).sub_const a).const_mul b).const_add c)
    have j (x) : deriv R x = deriv P x + (2*Q x*deriv Q x*B x + Q x^2*b) := by
      have k := (h x (mem_univ _)).differentiableAt.hasDerivAt.fun_add
        (((q.ana x (mem_univ _)).differentiableAt.hasDerivAt.fun_pow 2).fun_mul (u x))
      simpa only [R,Nat.cast_ofNat,Nat.reduceSub,pow_one] using k.deriv
    refine ⟨R,fun x hx ↦ (h x hx).add (((q.ana x hx).pow 2).mul
      (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))),?_,?_⟩
    · intro x hx
      rcases mem_insert_iff.mp hx with l|l
      · subst x
        simp only [R,B,sub_self,mul_zero,add_zero,c,mul_div_cancel₀ _ z,add_sub_cancel]
      · simp [R,(q.zero x).mpr l,p l]
    · intro x hx
      rw [j]
      rcases mem_insert_iff.mp hx with l|l
      · subst x
        simp only [B,sub_self,mul_zero,add_zero,b,mul_div_cancel₀ _ z]
        ring
      · simp [(q.zero x).mpr l,d l]

public lemma finite_rigidity (p : Post F a S) (t : S.Finite) (v : Tangent F a S V) :
    False := by
  obtain ⟨P,h,e,_⟩ := interpolate t V 0
  apply p.obstruction v
  intro ε l
  refine ⟨P,h,(e p.zero).trans v.zero,?_⟩
  intro x hx y hy
  simp only [Pi.sub_apply,e hx,e hy,sub_self,norm_zero]
  positivity

end
end MandelbrotArea.Periods.Perturbation
