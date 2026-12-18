module

public import MandelbrotArea.PolarSplit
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
# Behavior of a finite principal part at infinity
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Bornology

public lemma far (a : ℂ) : ∀ᶠ z in cobounded ℂ, z ≠ a := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop ‖a‖)]
    with z t e
  exact (ne_of_lt t) (congrArg norm e.symm)

public lemma tail_zero {v : ℂ → ℂ} {t : ℂ} (p : Tendsto (fun z ↦ z*v z)
    (cobounded ℂ) (𝓝 t)) : Tendsto v (cobounded ℂ) (𝓝 0) := by
  have l := tendsto_inv₀_cobounded.mul p
  rw [zero_mul] at l
  exact l.congr' (by filter_upwards [far 0] with z m using inv_mul_cancel_left₀ m _)

public lemma part_limit (p : AnalyticAt ℂ h 0) (n : ℕ) :
    Tendsto (fun z ↦ z*polar (n+1) h z) (cobounded ℂ) (𝓝 (coeff h n)) := by
  induction n generalizing h with
  | zero =>
    rw [Reversion.zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [far 0] with z d
    rw [polar,polar,pow_one,add_zero,mul_div_cancel₀ _ d]
  | succ n ih =>
    have b := tendsto_inv₀_cobounded (α:=ℂ)
    have s := (b.pow (n+1)).const_mul (h 0)
    have y := s.add (ih (p.dslope (c:=0)))
    rw [zero_pow (Nat.succ_ne_zero _),mul_zero,zero_add,Reversion.divided p] at y
    apply y.congr'
    filter_upwards [far 0] with z d
    conv_rhs => rw [polar,mul_add,pow_succ _ (n+1)]
    rw [inv_pow]
    field_simp

public theorem residue_limit (p : AnalyticAt ℂ h 0) (n : ℕ) (a : ℂ) :
    Tendsto (fun z ↦ z*polar (n+1) h (z-a)) (cobounded ℂ) (𝓝 (coeff h n)) := by
  have v := part_limit p n
  have t := (v.add ((tail_zero v).const_mul a)).comp (tendsto_sub_const_cobounded a)
  rw [mul_zero,add_zero] at t
  apply t.congr
  intro z
  simp only [comp_apply]
  ring

end
end MandelbrotArea.Periods.Susceptibility
