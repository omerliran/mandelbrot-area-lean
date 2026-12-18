module

public import MandelbrotArea.DeepLanding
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
Trapping with the prescribed exact period and multiplier bound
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

namespace DeepLanding
variable (h : DeepLanding c n r B)
include h

public lemma nearby (w : z ∈ closedBall c r) : ‖(quad c)^[n] z‖ ≤ 3*B := by
  have t := (h.move le_rfl w).1
  rw [dist_eq_norm] at t
  linarith only [h.size,h.near,t,norm_sub_norm_le ((quad c)^[n] z) (critical n c)]

public lemma enters : MapsTo ((quad c)^[n+1]) (ball c r) (closedBall c (9*B^2)) := by
  intro z u
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (h.nearby (ball_subset_closedBall u)) 2]

public lemma weight (w : z ∈ closedBall c r) :
    ‖mulAt c z (n+1)‖ ≤ 12*B*‖dyn c n‖ := by
  rw [mulAt,orbit]
  change ‖2 * (orbit c z n).1 * (orbit c z n).2‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_two,(state _ _ _).1]
  have y := mul_le_mul (h.nearby w) (h.move le_rfl w).2 (norm_nonneg _) (by
    have := h.width
    positivity)
  unfold mulAt at y
  linarith only [y]

public lemma exact_period (w : z ∈ closedBall c (9*B^2)) (s : 9*B^2 < r)
    (l : 0 < i) (e : (quad c)^[i] z = z) : n+1 ≤ i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  by_contra! t
  have a := h.prior (Nat.lt_of_succ_lt_succ t) (closedBall_subset_closedBall s.le w)
  have b := mem_closedBall.mp w
  rw [← e,iterate_succ_apply',dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at b
  nlinarith only [a,h.width,b]

public theorem chart (s : 9*B^2 < r) :
    ∃ H : ↑components, period H = n+1 ∧
      ∃ w, ‖w‖ ≤ 12*B*‖dyn c n‖ ∧ Dirichlet.g H w = c := by
  have b : 0 < 9*B^2 := by have := h.width; positivity
  have t := disk_attracts b s h.enters
  have v : c ∈ attracting := mem_iUnion.mpr ⟨_,t⟩
  rw [← components_cover] at v
  obtain ⟨H,d⟩ := mem_iUnion.mp v
  have j : period H ≤ n+1 := le_of_not_gt fun l ↦ (mem_layer.mp (period_spec H d)).2 _ l t
  rw [← Dirichlet.image H] at d
  obtain ⟨w,m,f⟩ := d
  obtain ⟨a,e⟩ := (inverseBranch (central H)).multiplier m
  have o : index (central H)+1 = period H := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos _)]
  rw [← Dirichlet.g,f] at a e
  obtain ⟨z,u,r,g⟩ := captured_in_disk (Nat.succ_pos n) a
    (h.enters.mono_left (closedBall_subset_ball s)) b.le
  have k : index (central H)+1 = n+1 :=
    le_antisymm (o.le.trans j) (h.exact_period u s (Nat.succ_pos _) r)
  have l := h.weight (closedBall_subset_closedBall s.le u)
  rw [← k,g,mulAt,e] at l
  exact ⟨H,o.symm.trans k,w,l,f⟩

end DeepLanding

end
end MandelbrotArea.Periods.Renorm.Visits
