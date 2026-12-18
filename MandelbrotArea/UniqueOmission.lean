module

public import MandelbrotArea.UniformOmissions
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
# A nonvanishing function attaining one at a single point

Subtract the value of a logarithm at the exceptional point.
The resulting logarithm omits two fixed values on the entire disk.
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

open Complex (exp I)

@[expose] public def winding : ℂ := 2*(π:ℂ)*I

public lemma winding_ne : winding ≠ 0 := by
  rw [winding]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

public structure Once (f : ℂ → ℂ) (b a : ℂ) (R : ℝ) : Prop where
  ana : AnalyticOnNhd ℂ f (ball b R)
  nz : ∀ t ∈ ball b R, f t ≠ 0
  hit : f a = 1
  unique : ∀ t ∈ ball b R, f t = 1 → t = a

public lemma Once.lift (h : Once f b a R) (p : a ∈ ball b R) :
    ∃ g, Omits g b R ∧ ‖g a‖ ≤ 1 ∧ ∀ z ∈ ball b R, f z = exp (2*winding*g z - winding) := by
  obtain ⟨H,m,_,q⟩ := h.ana.exists_log h.nz
  let V := fun z ↦ H z-H a
  have v : AnalyticOnNhd ℂ V (ball b R) := m.fun_sub analyticOnNhd_const
  have u : V a = 0 := sub_self _
  have k (z) (t : z ∈ ball b R) : f z = exp (V z) := by
    rw [show V z = _ from rfl,Complex.exp_sub,← q _ t,← q _ p,h.hit,div_one]
  have d (z) (t : z ∈ ball b R) (e : exp (V z) = 1) : V z = 0 := by
    rw [h.unique _ t ((k z t).trans e),u]
  have j : 2*winding ≠ 0 := mul_ne_zero two_ne_zero winding_ne
  have w : exp winding = 1 := Complex.exp_two_pi_mul_I
  let G := fun z ↦ (V z+winding)/(2*winding)
  refine ⟨G,⟨fun z t ↦ ((v z t).add analyticAt_const).div_const,?_,?_⟩,?_,?_⟩
  · intro z t
    apply div_ne_zero _ j
    intro r
    have e := d z t (by rw [eq_neg_of_add_eq_zero_left r,Complex.exp_neg,w,inv_one])
    rw [e,zero_add] at r
    exact winding_ne r
  · intro z t l
    have r := (div_eq_one_iff_eq j).mp l
    rw [two_mul] at r
    have y := add_right_cancel r
    exact winding_ne (y.symm.trans (d z t (by rw [y,w])))
  · unfold G
    rw [u,zero_add,norm_div,norm_mul,Complex.norm_two,
      div_le_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr winding_ne))]
    linarith [norm_nonneg winding]
  intro z t
  rw [show G z = _ from rfl,mul_div_cancel₀ _ j,add_sub_cancel_right,k _ t]

@[expose] public def toll (L : ℝ) := Real.exp ((2*cost L 1+1)*‖winding‖)

public lemma toll_one (L : ℝ) : 1 ≤ toll L := by
  have a := cost_one le_rfl L
  exact Real.one_le_exp_iff.mpr (mul_nonneg (by linarith only [a]) (norm_nonneg _))

public theorem Once.bounds (h : Once f b a R) (d : Core b R r D L)
    (p : a ∈ closedBall b r) (v : x ∈ closedBall b r) :
    ‖f x‖ ≤ toll L ∧ 1 ≤ toll L * ‖f x‖ := by
  obtain ⟨g,w,t,k⟩ := h.lift (d.inside p)
  have y := d.apply p v w le_rfl t
  have z := (Complex.abs_re_le_norm (2*winding*g x - winding)).trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_two] at z
  have m := mul_le_mul_of_nonneg_left y (norm_nonneg winding)
  rw [abs_le] at z
  rw [k x (d.inside v),Complex.norm_exp,toll,← Real.exp_add,Real.exp_le_exp,Real.one_le_exp_iff]
  constructor <;> linarith only [z.1,z.2,m]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
