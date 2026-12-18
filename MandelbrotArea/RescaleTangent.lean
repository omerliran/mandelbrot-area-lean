module

public import MandelbrotArea.RescaleBlocker
public import MandelbrotArea.SurgeryBarrierExterior
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# A local maximum principle for logarithmic derivative bounds
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

/-- Harmonic terms cannot compensate the strict positive second
difference at a point where the holomorphic map contracts. -/
public lemma descend (a : AnalyticAt ℂ f x) (b : ‖deriv f x‖ < 1) :
    ∀ᶠ z in 𝓝[≠] x, ‖f z - f x‖^2 < ‖z-x‖^2 := by
  have t := a.differentiableAt.hasDerivAt.tendsto_slope.norm.eventually_lt_const b
  filter_upwards [t,self_mem_nhdsWithin] with z h q
  have k := norm_pos_iff.mpr (sub_ne_zero.mpr (show z ≠ x from q))
  rw [slope_def_field,norm_div,div_lt_one k] at h
  exact pow_lt_pow_left₀ h (norm_nonneg _) (by decide)

public lemma squared (x y : ℂ) :
    ‖y‖^2 = ‖x‖^2 + ‖y-x‖^2 + (2*((y-x)*conj x)).re := by
  have h := Complex.normSq_add (y-x) x
  rw [sub_add_cancel,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at h
  rw [two_mul,Complex.add_re]
  linarith only [h]

public lemma no_max (p : AnalyticAt ℂ F x) :
    ¬(∀ᶠ z in 𝓝[≠] x, (F z).re < (F x).re) := by
  intro h
  have d : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun w ↦ Complex.exp (F w)) z :=
    p.cexp.eventually_analyticAt.mono (fun _ a ↦ a.differentiableAt)
  have m : IsLocalMax (norm ∘ (fun y ↦ Complex.exp (F y))) x := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with z v
    simp only [comp_apply,Complex.norm_exp,Real.exp_le_exp]
    exact (eq_or_ne z x).elim (fun l ↦ l ▸ le_rfl) (fun l ↦ (v l).le)
  obtain ⟨z,t,u⟩ := (h.and ((Complex.eventually_eq_of_isLocalMax_norm d m).filter_mono
    nhdsWithin_le_nhds)).exists
  have l := congrArg norm u
  simp only [Complex.norm_exp] at l
  exact (Real.exp_lt_exp.mpr t).ne l


public lemma strict (a : AnalyticAt ℂ f x) (b : ‖deriv f x‖ < 1)
    (p : AnalyticAt ℂ F x) :
    ¬ IsLocalMax (fun y ↦ (F y).re + dist y c^2 - ‖f y‖^2) x := by
  intro h
  let G := fun z ↦ F z + 2*((z-x)*conj (x-c)) - 2*((f z-f x)*conj (f x))
  have s : AnalyticAt ℂ G x := (p.add (analyticAt_const.mul
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const))).sub
    (analyticAt_const.mul ((a.sub analyticAt_const).mul analyticAt_const))
  apply no_max s
  filter_upwards [descend a b,show ∀ᶠ z in 𝓝[≠] x,
    (F z).re + dist z c^2 - ‖f z‖^2 ≤ (F x).re + dist x c^2 - ‖f x‖^2 from
    h.filter_mono nhdsWithin_le_nhds] with z q v
  have e := squared (x-c) (z-c)
  rw [sub_sub_sub_cancel_right] at e
  rw [dist_eq_norm,dist_eq_norm] at v
  simp only [G,sub_self,zero_mul,mul_zero,sub_zero,add_zero,Complex.sub_re,Complex.add_re]
  linarith only [q,e,v,squared (f x) (f z)]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
