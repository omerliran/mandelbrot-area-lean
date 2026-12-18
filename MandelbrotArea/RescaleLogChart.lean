module

public import MandelbrotArea.RescaleRestore
public import MandelbrotArea.RescaleTransfer
public import MandelbrotArea.LimitedOmission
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
# Continuous normalized logarithms for ratios with finitely many hits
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

open Complex (exp)
open Schottky Contacts
variable {Y Z W F G : ℂ → ℂ} {D H M η σ : ℝ}

/-- Normalize a logarithm at a chosen contact. The bound counts
distinct contacts and holds on the entire inner disk. -/
public lemma lift_value (v : Limited f c R q) (h : Core c R r D H)
    (p : a ∈ closedBall c r) (t : f a = 1) :
    ∃ F : ℂ → ℂ, F a = 0 ∧ ContinuousOn F (closedBall c r) ∧
      ∀ z ∈ closedBall c r, f z = exp (F z) ∧
        ‖F z‖ ≤ 4 * ‖turn q‖ * Punctures.cost H 1 := by
  obtain ⟨j,l,g,b,e,k⟩ := v.lift (h.inside p) t
  let F := fun z ↦ 2*turn j*(g z - g a)
  have y := k a (h.inside p)
  refine ⟨F,by simp [F],continuousOn_const.mul
    ((b.ana.continuousOn.mono (fun _ m ↦ h.inside m)).sub continuousOn_const),?_⟩
  intro z s
  have u : ‖turn j‖ ≤ ‖turn q‖ := by
    rw [norm_turn,norm_turn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ l) (norm_nonneg _)
  unfold F
  constructor
  · rw [show 2*turn j*(g z - g a) = (2*turn j*g z-turn j)-(2*turn j*g a-turn j) by ring,
      Complex.exp_sub,← k _ (h.inside s),← y,t,div_one]
  rw [norm_mul,norm_mul,Complex.norm_two]
  have t₀ : ‖g z-g a‖ ≤ 2*Punctures.cost H 1 :=
    (norm_sub_le _ _).trans (by linarith only [e,cost_one le_rfl H,h.apply p s b le_rfl e])
  exact (mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤2)) t₀
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- An exponential difference cannot stay small while its logarithm,
started at zero, reaches the half circle. -/
public lemma half_circle (k : ‖x-y‖ = 1/2) (u : ‖y‖ ≤ M) :
    Real.exp (-M)/4 ≤ dist (exp x) (exp y) := by
  have t := Complex.norm_exp_sub_one_sub_id_le (show ‖x-y‖ ≤ 1 by linarith only [k])
  have e : 1/4 ≤ ‖exp (x-y)-1‖ := by
    linarith only [norm_sub_norm_le (x-y) (exp (x-y)-1),k,
      (norm_sub_rev (x-y) (exp (x-y)-1)).trans_le t,
      congrArg (fun x : ℝ ↦ x^2) k]
  rw [dist_eq_norm,show exp x - exp y = exp y * (exp (x-y)-1) by
    rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one],norm_mul]
  exact (by ring : Real.exp (-M)/4 = Real.exp (-M)*(1/4)).trans_le
    (mul_le_mul (pole_bounds u).1 e (by norm_num) (norm_nonneg _))

public lemma lift_close (j : IsPreconnected S) (p : a ∈ S) (v : c ∈ S)
    (b : ContinuousOn F S) (d : ContinuousOn G S) (w : F a = G a)
    (u : ∀ z ∈ S, ‖G z‖ ≤ M)
    (h : ∀ z ∈ S, dist (exp (F z)) (exp (G z)) < Real.exp (-M)/4) :
    dist (F c) (G c) < 1/2 := by
  by_contra! t
  obtain ⟨z,k,q⟩ := j.intermediate_value (f:=fun z ↦ dist (F z) (G z)) p v
    (by simp only [dist_eq_norm]; exact (b.sub d).norm)
    (show 1/2 ∈ Icc (dist (F a) (G a)) (dist (F c) (G c)) from
      ⟨by rw [w,dist_self];norm_num,t⟩)
  exact (h z k).not_ge (half_circle ((dist_eq_norm _ _).symm.trans q) (u z k))

@[expose] public def demand (M : ℝ) := 8 * Real.exp M * (1 + Real.exp M)

public lemma demand_one (m : 0 ≤ M) : 1 ≤ demand M := by
  unfold demand
  nlinarith only [Real.one_le_exp_iff.mpr m]

public lemma meets (m : 0 ≤ M) (h : demand M * d ≤ 1 + Real.exp M) :
    d < Real.exp (-M)/4 := by
  rw [Real.exp_neg,inv_eq_one_div,div_div,lt_div_iff₀ (by positivity)]
  have a := Real.one_le_exp_iff.mpr m
  unfold demand at h
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 1 + Real.exp M)
  linarith only [h,a]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
