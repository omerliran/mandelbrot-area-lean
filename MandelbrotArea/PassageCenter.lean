module

public import MandelbrotArea.PassageScales
public import MandelbrotArea.DiskZero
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The diagonal intersection and horizontal error

A circle comparison locates a parameter a with H(a,0) = a.
Schwarz applied to the horizontal defect controls its variation
on arbitrarily small disks about this new parameter.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}
variable {D a ρ τ s u y : ℂ} {B : ℝ}

namespace Tube
variable (h : Tube c D r d B H m)
include h

public lemma margin (l : dist a c ≤ r) : dist a c ≤ 3*r := by linarith [h.radius]

public lemma horizontal (l : dist s c ≤ 3*r) (k : ‖z‖ < r) :
    AnalyticAt ℂ (fun x ↦ H (x,z)) s :=
  (h.back _ _ l k).analytic.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

public lemma upright (l : dist s c ≤ r) (k : ‖z‖ < r) :
    AnalyticAt ℂ (fun x ↦ H (s,x)) z :=
  (h.back _ _ (h.margin l) k).analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

public theorem center : ∃ a, dist a c ≤ r ∧ H (a,0) = a := by
  have zp : ‖(0:ℂ)‖ < r := by rw [norm_zero]; exact h.radius
  have v := norm_pos_iff.mpr h.cross
  let F := fun x ↦ x - H (x,0)
  let L := fun x ↦ D*(x-c)
  have f (z) (hz : z ∈ closedBall c r) : DifferentiableAt ℂ F z :=
    differentiableAt_id.sub (h.horizontal (h.margin hz) zp).differentiableAt
  have g : Differentiable ℂ L := fun _ ↦ (differentiableAt_const D).mul
    (differentiableAt_id.sub (differentiableAt_const c))
  obtain ⟨a,l,o⟩ := Return.local_zero_of_positive h.radius f (fun z _ ↦ g z)
    (mem_closedBall_self h.radius.le) (by simp [L]) (by
      intro z hz
      apply Return.quotient
      have t := mem_sphere.mp hz
      apply (h.defect z 0 (h.margin t.le) zp).trans_lt
      rw [show L z = D*(z-c) from rfl,norm_mul,← dist_eq_norm,t]
      linarith [mul_pos v h.radius])
  exact ⟨a,l,(sub_eq_zero.mp o).symm⟩

public theorem variation (l : dist a c ≤ r) (k : ‖z‖ < r) (w : dist s a < r) :
    ‖(s - H (s,z)) - (a - H (a,z)) - D*(s-a)‖ ≤ ‖D‖/50000 * dist s a := by
  let E := fun x ↦ x - H (x,z) - D*(x-c)
  have p := h.radius
  have y (x) (hx : x ∈ ball a r) : dist x c ≤ 3*r :=
    (dist_triangle x a c).trans (by linarith [mem_ball.mp hx])
  have f : DifferentiableOn ℂ E (ball a r) := by
    intro x hx
    exact ((differentiableAt_id.sub (h.horizontal (y x hx) k).differentiableAt).sub
      ((differentiableAt_const D).mul
      (differentiableAt_id.sub (differentiableAt_const c)))).differentiableWithinAt
  have o : MapsTo E (ball a r) (closedBall (E a) (‖D‖*r/50000)) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (h.defect x z (y _ hx) k)
      (h.defect a z (h.margin l) k)).trans (by linarith))
  have u := Complex.dist_le_div_mul_dist_of_mapsTo_ball f o (mem_ball.mpr w)
  rw [dist_eq_norm,show E s - E a = (s - H (s,z)) - (a - H (a,z)) - D*(s-a) by unfold E; ring,
    show ‖D‖*r/50000/r = ‖D‖/50000 by field_simp] at u
  exact u

end Tube

end
end MandelbrotArea.Periods.Renorm.Landing
