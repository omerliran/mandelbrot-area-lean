module

public import MandelbrotArea.RescaleContact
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

/-!
# Logarithmic derivative bound linear in the number of returns to a value
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

@[expose] public def rate : ℝ := 4*‖winding‖*Punctures.cost 2 1+1

public lemma rate_large : 1 ≤ rate := by
  have a : 0 ≤ Punctures.cost 2 1 := zero_le_one.trans (Punctures.cost_one le_rfl 2)
  exact le_add_of_nonneg_left (by positivity)

public lemma limit_rate (a : Limited f w (4*r) p) (e : f w = 1) (o : 0 < r)
    (m : x ∈ ball w r) : r * ‖deriv f x / f x‖ ≤ rate * (p+1:ℝ) := by
  have b : 0 < 4*r := by positivity
  obtain ⟨j,t,g,h,u,z⟩ := a.lift (mem_ball_self b) e
  have c : Core w (4*r) (2*r) (2*r) 2 := ⟨by positivity,by linarith,by linarith⟩
  have d : ball x r ⊆ closedBall w (2*r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by
      linarith only [mem_ball.mp m]))
  have k := d (mem_ball_self o)
  have y := fun a (v : a ∈ closedBall w (2*r)) ↦
    c.apply (mem_closedBall_self (by positivity)) v h le_rfl u
  have u' : MapsTo g (ball x r) (closedBall (g x) (2 * Punctures.cost 2 1)) := by
    intro a v
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [y _ (d v),y _ k])
  have l := Complex.norm_deriv_le_div_of_mapsTo_ball
    (h.ana.differentiableOn.mono (d.trans (fun _ v ↦ c.inside v))) u' o
  let H := fun y ↦ 2*Punctures.turn j*g y - Punctures.turn j
  have v : AnalyticOnNhd ℂ H (ball w (4*r)) := fun a s ↦
    (analyticAt_const.mul (h.ana a s)).sub analyticAt_const
  have F : HasDerivAt H (2*Punctures.turn j*deriv g x) x :=
    (((h.ana x (c.inside k)).differentiableAt.hasDerivAt).const_mul _).sub_const _
  rw [← log_derivative isOpen_ball v z (c.inside k),F.deriv,norm_mul,norm_mul,
    Complex.norm_two,norm_turn]
  have t' : (j:ℝ)+1 ≤ (p:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ t
  have t₀ : 0 ≤ Punctures.cost 2 1 := zero_le_one.trans (Punctures.cost_one le_rfl _)
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ o).mp l)
    (show (0:ℝ) ≤ ((j:ℝ)+1)*‖winding‖ by positivity),
    mul_le_mul_of_nonneg_right t' (show 0 ≤ ‖winding‖*Punctures.cost 2 1 by positivity),
    Nat.cast_nonneg (α:=ℝ) p]

public theorem zero_rate (a : (quad c)^[n] w = 0) (o : 0 < r)
    (l : i < n) (b : ∀ z ∈ ball w (4*r), (quad c)^[i] z ≠ 0)
    (s : ∃ I : Finset ℂ, I.card ≤ p ∧ ∀ z ∈ ball w (4*r), (quad c)^[n] z = 0 → z ∈ I)
    (m : x ∈ ball w r) : r * speed c i x ≤ rate * (p+1:ℝ) := by
  let F := (quad c)^[i]
  have d : F w ≠ 0 := b w (mem_ball_self (by positivity))
  have u : Limited (fun z ↦ F z / F w) w (4*r) p := by
    refine ⟨fun z _ ↦ (iterate_entire c i z (mem_univ _)).div_const,
      fun z h ↦ div_ne_zero (b z h) d,?_⟩
    obtain ⟨I,k,f⟩ := s
    refine ⟨I,k,?_⟩
    intro z h e
    have E : (quad c)^[i] z = (quad c)^[i] w := (div_eq_one_iff_eq d).mp e
    exact f z h (by rw [← Nat.sub_add_cancel l.le,iterate_add_apply,E,
      ← iterate_add_apply,Nat.sub_add_cancel l.le,a])
  have t := limit_rate u (div_self d) o m
  have j : HasDerivAt F (deriv F x) x :=
    (iterate_entire c i x (mem_univ _)).differentiableAt.hasDerivAt
  rw [(j.div_const (F w)).deriv,div_div_div_cancel_right₀ d] at t
  exact t

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
