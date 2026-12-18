module

public import MandelbrotArea.PartialFractions
public import MandelbrotArea.VanishCoefficients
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
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
All the moments of a rational function, including those beyond its order at infinity
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}



open Bornology
variable {S : Finset ℂ} {H : ℂ → ℂ → ℂ}

public lemma off_coeff {a : ℂ} (h : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z ↦ g z - a) (n+1) = coeff g (n+1) := by
  simp only [coeff,iteratedDeriv_fun_sub h.contDiffAt contDiffAt_const,
    iteratedDeriv_const,ite_eq_right (Nat.succ_ne_zero _),sub_zero]

namespace Parts

variable (b : Parts S n f H)
include b

public lemma next_part {L : ℂ} (e : Tendsto (fun z ↦ z*f z) (cobounded ℂ) (𝓝 L)) :
    Parts S n (fun z ↦ z*f z - L)
      (fun a u ↦ (a+u)*H a u - u^(n+1)*L) where
  off z l := (analyticAt_id.fun_mul (b.off z l)).fun_sub analyticAt_const
  local_analytic a l := ((analyticAt_const.fun_add analyticAt_id).fun_mul
    (b.local_analytic _ l)).fun_sub ((analyticAt_id.fun_pow _).fun_mul analyticAt_const)
  eqn a l u k := by rw [b.eqn a l _ k]; ring
  far := by simpa only [sub_self] using e.sub_const L

omit b in
lemma next_limit (p : AnalyticAt ℂ g 0) (q : g 0 = 0)
    (s : ∀ z : ℂ, z ≠ 0 → g z⁻¹ = f z) :
    Tendsto (fun z ↦ z*f z) (cobounded ℂ) (𝓝 (dslope g 0 0)) := by
  apply ((p.dslope (c:=0)).continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr'
  filter_upwards [Susceptibility.far 0] with z e
  rw [comp_apply,dslope_of_ne _ (inv_ne_zero e),slope_def_field,q,s z e,
    sub_zero,sub_zero,div_inv_eq_mul,mul_comm]

public theorem all_moments (p : AnalyticAt ℂ g 0) (q : g 0 = 0)
    (s : ∀ z : ℂ, z ≠ 0 → g z⁻¹ = f z) (m : ℕ) :
    coeff g (m+1) = ∑ a ∈ S, coeff (fun u ↦ H a u * (a+u)^m) n := by
  induction m generalizing f g H with
  | zero =>
    have w := tendsto_nhds_unique (next_limit p q s) b.sum_residues
    rw [← Reversion.zero (dslope g 0),Reversion.divided p] at w
    simpa only [pow_zero,mul_one] using w
  | succ m ih =>
    let L := ∑ a ∈ S, coeff (H a) n
    let G := fun z ↦ dslope g 0 z - L
    have y : AnalyticAt ℂ G 0 := p.dslope.fun_sub analyticAt_const
    have u : G 0 = 0 := by
      exact sub_eq_zero.mpr (tendsto_nhds_unique (next_limit p q s) b.sum_residues)
    have v := ih (b.next_part b.sum_residues) y u (fun z h ↦ by
      unfold G
      rw [dslope_of_ne _ (inv_ne_zero h),slope_def_field,q,s z h,sub_zero,sub_zero,
        div_inv_eq_mul,mul_comm])
    have e : coeff G (m+1) = coeff g (m+1+1) :=
      (off_coeff p.dslope _).trans (Reversion.divided p _)
    rw [← e,v]
    apply Finset.sum_congr rfl
    intro a l
    have t : AnalyticAt ℂ (fun z ↦ (a+z)^m) 0 :=
      (analyticAt_const.fun_add analyticAt_id).fun_pow m
    apply compare_coeff (k:=n+1) _ (((b.next_part b.sum_residues).local_analytic _ l).fun_mul t)
      ((b.local_analytic a l).fun_mul ((analyticAt_const.fun_add analyticAt_id).fun_pow _))
      n.lt_succ_self
    refine ⟨fun z ↦ -L*(a+z)^m,analyticAt_const.fun_mul t,Eventually.of_forall ?_⟩
    intro z
    dsimp only [L,id_eq]
    ring

end Parts

end
end MandelbrotArea.Periods.Susceptibility
