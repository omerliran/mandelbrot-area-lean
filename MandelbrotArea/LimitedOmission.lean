module

public import MandelbrotArea.WindingChoice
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Two-sided bounds for a nonzero map with finitely many preimages of one
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Complex (exp)

public lemma Limited.lift (h : Limited f b R p) (m : a ∈ ball b R) (e : f a = 1) :
    ∃ j ≤ p, ∃ g, Omits g b R ∧ ‖g a‖ ≤ 1 ∧
      ∀ z ∈ ball b R, f z = exp (2*turn j*g z - turn j) := by
  obtain ⟨H,u,_,q⟩ := h.ana.exists_log h.nz
  let V := fun z ↦ H z-H a
  have v : AnalyticOnNhd ℂ V (ball b R) := u.fun_sub analyticOnNhd_const
  have t : V a = 0 := sub_self _
  have k (z) (l : z ∈ ball b R) : f z = exp (V z) := by
    rw [show V z = _ from rfl,Complex.exp_sub,← q _ l,← q _ m,e,div_one]
  obtain ⟨I,i,r⟩ := h.level
  obtain ⟨j,l,s⟩ := free_turn I i V
  have d (z) (w : z ∈ ball b R) (y : exp (V z) = 1) : (V z)^2 ≠ (turn j)^2 :=
    s _ (r _ w ((k z w).trans y))
  have a₀ : 2*turn j ≠ 0 := mul_ne_zero two_ne_zero (turn_ne _)
  let G := fun z ↦ (V z+turn j)/(2*turn j)
  refine ⟨j,l,G,⟨fun z w ↦ ((v z w).add analyticAt_const).div_const,?_,?_⟩,?_,?_⟩
  · intro z w
    apply div_ne_zero _ a₀
    intro r
    have o := eq_neg_of_add_eq_zero_left r
    exact d _ w (by rw [o,Complex.exp_neg,turn_exp,inv_one]) (by rw [o,neg_sq])
  · intro z w y
    have r := (div_eq_one_iff_eq a₀).mp y
    rw [two_mul] at r
    have o := add_right_cancel r
    exact d _ w (by rw [o,turn_exp]) (by rw [o])
  · unfold G
    rw [t,zero_add,norm_div,norm_mul,Complex.norm_two,
      div_le_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr (turn_ne _)))]
    linarith [norm_nonneg (turn j)]
  intro z w
  rw [show G z = _ from rfl,mul_div_cancel₀ _ a₀,add_sub_cancel_right,k _ w]

@[expose] public def ceiling (L : ℝ) (p : ℕ) := Real.exp ((2*cost L 1+1)*‖turn p‖)

public lemma ceiling_one (L : ℝ) (p : ℕ) : 1 ≤ ceiling L p := by
  have a := cost_one le_rfl L
  exact Real.one_le_exp_iff.mpr (mul_nonneg (by linarith only [a]) (norm_nonneg _))

public theorem Limited.bound (h : Limited f b R p) (d : Core b R r D L)
    (v : a ∈ closedBall b r) (e : f a = 1) (u : x ∈ closedBall b r) :
    ‖f x‖ ≤ ceiling L p := by
  obtain ⟨j,l,g,w,t,k⟩ := h.lift (d.inside v) e
  have y := d.apply v u w le_rfl t
  have z := (Complex.re_le_norm (2*turn j*g x - turn j)).trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_two] at z
  have r : ‖turn j‖ ≤ ‖turn p‖ := by
    rw [norm_turn,norm_turn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ l) (norm_nonneg _)
  rw [k x (d.inside u),Complex.norm_exp,ceiling,Real.exp_le_exp]
  have o : 0 ≤ 2*cost L 1+1 := by linarith only [cost_one le_rfl L]
  linarith only [z,mul_le_mul_of_nonneg_left y (norm_nonneg (turn j)),
    mul_le_mul_of_nonneg_left r o]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
