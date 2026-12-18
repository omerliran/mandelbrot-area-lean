module

public import MandelbrotArea.LateMark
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
# The derivative of a crossing with one controlled mark

The normalized difference vanishes at the crossing. Its uniform
disk bound thus bounds the derivative directly by Schwarz.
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

public lemma Graphs.single (p : 0 < R) (u : AnalyticOnNhd ℂ g (ball c R))
    (e : g c = c) (a : AnalyticOnNhd ℂ f (ball c R))
    (l : ∀ z ∈ ball c R, f z ≠ z)
    (h : ∀ z ∈ ball c R, dist (g z) (f z) ≤ B * dist z (f z)) :
    R * ‖1-deriv g c‖ ≤ (1+B)*dist c (f c) := by
  let W := fun z ↦ (id z - g z)/(id z - f z)
  have d (z) (t : z ∈ ball c R) := sub_ne_zero.mpr (l z t).symm
  have j : AnalyticOnNhd ℂ W (ball c R) := fun z t ↦
    (analyticAt_id.sub (u z t)).div (analyticAt_id.sub (a z t)) (d z t)
  have v : MapsTo W (ball c R) (closedBall (W c) (1+B)) := by
    intro z t
    have m := dist_triangle_right z (g z) (f z)
    simp only [mem_closedBall,W,id_eq,e,sub_self,zero_div,dist_zero_right,
      norm_div,← dist_eq_norm]
    rw [div_le_iff₀ (dist_pos.mpr (l z t).symm)]
    linarith only [m,h z t]
  have b := mem_ball_self (x:=c) p
  have r := d c b
  have k := (le_div_iff₀ p).mp
    (Complex.norm_deriv_le_div_of_mapsTo_ball j.differentiableOn v p)
  have t : deriv W c = (1-deriv g c)/(c-f c) := by
    unfold W
    rw [(((hasDerivAt_id c).fun_sub (u c b).differentiableAt.hasDerivAt).fun_div
      ((hasDerivAt_id c).fun_sub (a c b).differentiableAt.hasDerivAt) r).deriv,id_eq,e]
    field_simp
    ring
  rw [t,norm_div,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr r),← dist_eq_norm c (f c),
    mul_comm _ R] at k
  exact k

@[expose] public def lateCost (t : ℝ) :=
  800000000 * (1+100000000000000 * bufferCost t) * t^2

public theorem FirstHit.late_gap (h : FirstHit c n) (v : NoShort c n) (p : 0 < R)
    (s : Schottky.clear c R n) (l : j < n) (q : n+1 ≤ 2*(j+1))
    (d : 1 ≤ 8*‖dyn c (j+1)‖) :
    R * ‖centerDerivative c n‖ ≤ lateCost (‖critical j c‖ * ‖dyn c n‖) := by
  obtain ⟨g,u,b⟩ := Schottky.moving s le_rfl ((critical_eq _ _).symm.trans h.hit) p
  have k : ball c (Rigidity.safe (R/4)) ⊆ ball c R :=
    ball_subset_ball (by unfold Rigidity.safe; linarith)
  have t := Graphs.single (Rigidity.safe_pos (by positivity : 0 < R/4)) (u.ana.mono k) b
    ((Rigidity.marks u l).ana.mono k)
    (fun _ a ↦ Rigidity.other s u (Nat.succ_pos j) l _ (k a))
    (fun _ a ↦ h.late_control v p s u b l q d a)
  rw [Rigidity.meet b,return_offset,Rigidity.safe] at t
  have w := u.crossing (k:=0) p b (by simpa using s)
  simp only [Nat.zero_add,critical,deriv_id,show dyn c 0 = 1 from rfl,one_mul] at w
  rw [centerDerivative,w,norm_mul,norm_mul,norm_mul,Complex.norm_two,lateCost]
  linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg ‖dyn c n‖)]

end
end MandelbrotArea.Periods.Renorm.Visits
