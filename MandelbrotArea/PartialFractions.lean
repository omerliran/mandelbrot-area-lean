module

public import MandelbrotArea.FiniteLiouville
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
# Partial fractions from finitely many local Laurent numerators
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Bornology
variable {S : Finset ℂ} {H : ℂ → ℂ → ℂ}

public structure Parts (S : Finset ℂ) (n : ℕ) (f : ℂ → ℂ) (H : ℂ → ℂ → ℂ) : Prop where
  off : ∀ z ∉ S, AnalyticAt ℂ f z
  local_analytic : ∀ a ∈ S, AnalyticAt ℂ (H a) 0
  eqn : ∀ a ∈ S, ∀ z : ℂ, z ≠ 0 → H a z = z^(n+1) * f (a+z)
  far : Tendsto f (cobounded ℂ) (𝓝 0)

namespace Parts

variable (b : Parts S n f H)
include b

public lemma polar_sum (m : c ∉ S) : f c = ∑ a ∈ S, polar (n+1) (H a) (c-a) := by
  apply sub_eq_zero.mp
  apply removable_zero (S:=S) (f:=fun z ↦ f z - ∑ a ∈ S, polar (n+1) (H a) (z-a)) _ _ _ m
  · intro z t
    apply (b.off z t).fun_sub
    apply Finset.analyticAt_fun_sum
    intro a j
    have v := sub_ne_zero.mpr (show z ≠ a from fun e ↦ t (e ▸ j))
    exact (polar_analytic (n+1) (H a) v).comp_of_eq
      (show AnalyticAt ℂ (fun u ↦ u-a) z from analyticAt_id.fun_sub analyticAt_const) rfl
  · intro a t
    have k : AnalyticAt ℂ (fun z ↦ ∑ w ∈ S.erase a, polar (n+1) (H w) (a+z-w)) 0 := by
      apply Finset.analyticAt_fun_sum
      intro w y
      have v : a+0-w ≠ 0 := by rw [add_zero]; exact sub_ne_zero.mpr (Finset.mem_erase.mp y).1.symm
      exact (polar_analytic (n+1) (H w) v).comp_of_eq (show AnalyticAt ℂ (fun u ↦ a+u-w) 0
        from (analyticAt_const.fun_add analyticAt_id).fun_sub analyticAt_const) rfl
    apply ((polar_subtract (b.local_analytic a t) (n+1)).sub (regular k)).congr
    filter_upwards [self_mem_nhdsWithin] with z l
    have d : z ≠ 0 := l
    rw [b.eqn a t z d,mul_div_cancel_left₀ _ (pow_ne_zero _ d),
      ← Finset.add_sum_erase S _ t,add_sub_cancel_left,sub_add_eq_sub_sub]
  · have t : Tendsto (fun z ↦ ∑ a ∈ S, polar (n+1) (H a) (z-a)) (cobounded ℂ) (𝓝 0) := by
      simpa using tendsto_finsetSum (a:=fun _ ↦ (0:ℂ)) S
        (fun a j ↦ tail_zero (residue_limit (b.local_analytic a j) n a))
    simpa using b.far.sub t

public theorem reconstruction (m : c ∉ S) :
    f c = ∑ a ∈ S, coeff (fun u ↦ H a u * (c-a-u)⁻¹) n := by
  rw [b.polar_sum m]
  exact Finset.sum_congr rfl fun a j ↦ polar_coeff (b.local_analytic _ j)
    (sub_ne_zero.mpr (show c ≠ a from fun e ↦ m (e ▸ j))) n

public theorem sum_residues :
    Tendsto (fun z ↦ z*f z) (cobounded ℂ) (𝓝 (∑ a ∈ S, coeff (H a) n)) := by
  have l := tendsto_finsetSum (a:=fun a ↦ coeff (H a) n) S
    (fun a t ↦ residue_limit (b.local_analytic a t) n a)
  apply l.congr'
  filter_upwards [(eventually_all_finset S).mpr
    (fun z _ ↦ Susceptibility.far z)] with z m
  rw [b.polar_sum (fun t ↦ m z t rfl),Finset.mul_sum]

end Parts

end
end MandelbrotArea.Periods.Susceptibility
