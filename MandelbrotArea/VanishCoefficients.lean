module

public import MandelbrotArea.CriticalTrace
public import MandelbrotArea.Reversion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Reading a finite jet from an analytic error term
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}



namespace Vanishes

public lemma iff_coeff (p : AnalyticAt ℂ f 0) :
    Vanishes k f ↔ ∀ i < k, coeff f i = 0 := by
  constructor
  · rintro ⟨h,a,e⟩ i t
    rw [coeff_congr e,coeff_shift a,ite_eq_right (not_le.mpr t)]
  induction k generalizing f with
  | zero => exact fun _ ↦ ⟨f,p,Eventually.of_forall fun _ ↦ by simp⟩
  | succ k ih =>
    intro h
    have v := h 0 (Nat.succ_pos _)
    rw [Reversion.zero] at v
    obtain ⟨g,a,e⟩ := ih (f:=dslope f 0) p.dslope (fun i l ↦ by
      rw [Reversion.divided p]; exact h _ (Nat.succ_lt_succ l))
    refine ⟨g,a,?_⟩
    filter_upwards [e] with z t
    have s := sub_smul_dslope f 0 z
    rw [sub_zero,smul_eq_mul,v,sub_zero,t,← mul_assoc,← pow_succ'] at s
    exact s.symm

public lemma compose (a : Vanishes k f) (t : AnalyticAt ℂ g 0) (v : g 0 = 0) :
    Vanishes k fun z ↦ f (g z) := by
  obtain ⟨h,y,s⟩ := a
  obtain ⟨G,q,b⟩ := first_factor t v
  refine ⟨_,(q.fun_pow k).fun_mul (y.comp_of_eq t v),?_⟩
  have u := t.continuousAt.tendsto
  rw [v] at u
  filter_upwards [u.eventually s,b] with z l e
  rw [l,e,pow_one,mul_pow,mul_assoc,comp_apply,e,pow_one]

public lemma lower (p : Vanishes k f) (d : i ≤ k) : Vanishes i f := by
  obtain ⟨g,a,e⟩ := p
  refine ⟨_,(analyticAt_id.fun_pow (k-i)).fun_mul a,?_⟩
  filter_upwards [e] with z h
  rw [h,id_eq,← mul_assoc,← pow_add,Nat.add_sub_of_le d]

public lemma euler_factor (p : AnalyticAt ℂ f 0) (t : Vanishes k (fun z ↦ f z - 1)) :
    Vanishes k fun z ↦ z * deriv f z := by
  apply (iff_coeff (f:=fun z ↦ z * deriv f z) (analyticAt_id.fun_mul p.deriv)).mpr
  intro i l
  cases i with
  | zero => rw [Reversion.zero,zero_mul]
  | succ i =>
    rw [Reversion.shift p.deriv,Reversion.diff]
    have h := (iff_coeff (p.fun_sub analyticAt_const)).mp t (i+1) l
    simp only [coeff,iteratedDeriv_fun_sub p.contDiffAt contDiffAt_const,
      iteratedDeriv_const,ite_eq_right (Nat.succ_ne_zero i),sub_zero] at h
    exact mul_eq_zero_of_right _ h

end Vanishes

public lemma compare_coeff (v : Vanishes k (fun z ↦ f z - g z))
    (p : AnalyticAt ℂ f 0) (r : AnalyticAt ℂ g 0) (l : i < k) :
    coeff f i = coeff g i := by
  have t := (Vanishes.iff_coeff (p.fun_sub r)).mp v i l
  simpa only [coeff,iteratedDeriv_fun_sub p.contDiffAt r.contDiffAt,sub_div,sub_eq_zero] using t

end
end MandelbrotArea.Periods.Susceptibility
