module

public import MandelbrotArea.SurgeryBarrierInner
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Controlling the contribution of every zero in a level component
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

open Sublevel

public structure LevelSet (S : Set ℂ) (F : ℂ → ℂ) (B : ℝ) : Prop
    extends Region S F B where
  entire : AnalyticOnNhd ℂ F univ
  strict : ∀ z ∈ S, ‖F z‖ < B

namespace LevelSet
variable (h₀ : LevelSet S F B)
include h₀

public lemma exterior (p : 0 < b) (l : b < B) (e : F a = 0) (m : a ∈ S) :
    ∃ Q, Exterior (lower S F b) a (radius S a) Q := by
  have y := radius_pos h₀.op h₀.bounded m
  have t (u : ℝ) : ∃ z, 1 < u → dist z a = radius S a*u ∧ B ≤ ‖F z‖ := by
    by_cases v : 1 < u
    · obtain ⟨z,f⟩ := crossing h₀.toRegion h₀.entire m (le_mul_of_one_le_right y.le v.le)
      exact ⟨z,fun _ ↦ f⟩
    exact ⟨0,fun w ↦ (v w).elim⟩
  choose Q k using t
  obtain ⟨j,q⟩ := reduce h₀.toRegion h₀.entire p l
  have v : a ∈ closure (lower S F b) := subset_closure ⟨m,by
    change ‖F a‖ < b
    rwa [e,norm_zero]⟩
  obtain ⟨ε,w,u,r⟩ := buffer h₀.bounded h₀.op j.bounded.isCompact_closure q v
  refine ⟨Q,y,fun z g ↦ dist_pos.mpr ?_,fun _ i ↦ (k _ i).1,
    ε,w,u,fun b i ↦ r (Q b) (fun f ↦ (h₀.strict _ f).not_ge (k _ i).2)⟩
  rintro rfl
  have u₀ := j.edge _ g
  rw [e,norm_zero] at u₀
  exact p.ne u₀

public lemma linear (p : 0 < b) (l : b < B) (e : F a = 0) (d : 0 < dist c a) :
    Bound (lower S F b) c (fun z ↦ z-a) (dist c a * price (radius S a/dist c a)) := by
  by_cases m : a ∈ S
  · obtain ⟨Q,t⟩ := h₀.exterior p l e m
    exact t.comparison d
  have y := (reduce h₀.toRegion h₀.entire p l).2
  have v : radius S a = 0 := infDist_zero_of_mem m
  rw [v,zero_div,show price 0 = 1 by simp [price],mul_one,dist_eq_norm c]
  exact original (f:=fun z ↦ z-a) (fun _ _ ↦ analyticAt_id.sub analyticAt_const)
    (fun z i ↦ sub_ne_zero.mpr (fun f ↦ m (f ▸ y i)))

public lemma factor (p : 0 < b) (l : b < B) (e : F a = 0) (d : 0 < dist c a) :
    Bound (lower S F b) c (fun z ↦ (z-a)/(c-a)) (price (radius S a/dist c a)) := by
  have t : c-a ≠ 0 := sub_ne_zero.mpr (dist_pos.mp d)
  have v := (h₀.linear p l e d).mul (original (f:=fun _ ↦ (c-a)⁻¹)
    (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ inv_ne_zero t))
  rw [norm_inv,← dist_eq_norm,mul_right_comm,mul_inv_cancel₀ d.ne',one_mul] at v
  simpa only [div_eq_mul_inv] using v

end LevelSet
end Barrier

end
end MandelbrotArea.Periods.Surgery
