module

public import MandelbrotArea.CriticalNeighbor
public import MandelbrotArea.StrictImage
public import MandelbrotArea.LowerGrowth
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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A disk mapped strictly inside itself forces attraction

This works when only short attracting periods have been excluded.
It therefore applies to the initial orbit segment at a center of
any longer period.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

public theorem disk_attracts (u : 0 < r) (l : r < R)
    (m : MapsTo ((quad c)^[q]) (ball z R) (closedBall z r)) :
    c ∈ test q := by
  let F := (quad c)^[q]
  have e : Differentiable ℂ F := fun x ↦ (state c x q).2.differentiableAt
  have d : closedBall z r ⊆ ball z R := closedBall_subset_ball l
  have b : StrictImage (ball z R) (closedBall z r) F (R+‖z‖) := by
    refine ⟨by linarith [norm_nonneg z],?_,isOpen_ball,isCompact_closedBall _ _,d,
      e.differentiableOn,m⟩
    intro x h
    rw [mem_ball_zero_iff]
    have t := mem_ball.mp h
    rw [dist_eq_norm] at t
    linarith [norm_sub_norm_le x z]
  obtain ⟨j,h⟩ := b.contracts (by norm_num : 0 < (1:ℝ)/2)
  have f : MapsTo F (closedBall z r) (closedBall z r) := m.mono_left d
  have y := f.iterate j
  have g : ∀ x ∈ closedBall z r, ∀ w ∈ closedBall z r,
      dist (F^[j] x) (F^[j] w) ≤ 1/2 * dist x w := by
    intro x hx w hw
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ e.iterate j y) (fun y t ↦ (h y t).le) hw hx
  let K : NNReal := ⟨1/2,by norm_num⟩
  have k : ContractingWith K (y.restrict _ _ _) :=
    ⟨show (1:ℝ)/2 < 1 by norm_num,LipschitzWith.of_dist_le_mul fun x w ↦ g _ x.2 _ w.2⟩
  obtain ⟨x,hx,p,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    y k (mem_closedBall_self u.le) (edist_ne_top _ _)
  have a : F x = x := by
    have t := g _ (f hx) _ hx
    change F^[j] x = x at p
    rw [← iterate_succ_apply,iterate_succ_apply',p] at t
    exact dist_le_zero.mp (by linarith)
  have w := b.attracts (d hx) a
  change ‖deriv ((quad c)^[q]) x‖ < 1 at w
  rw [(state c x q).2.deriv] at w
  exact ⟨x,(state c x q).1.trans a,w⟩

public lemma radius_bound (d : c ∉ test q) (h : Pullback c z q R g)
    {b : ℝ} (p : 0 < b) (l : b < 1) :
    b * ‖deriv g 0‖ ≤ (1+b)^2 * (dist (g 0) z + b*R) := by
  by_contra! t
  have w : dist (g 0) z + b*R < b/(1+b)^2 * ‖deriv g 0‖ := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity),mul_comm _ ((1+b)^2)]
    exact t
  have u := h.pos
  obtain ⟨A,i,j⟩ := exists_between (show b*R < b/(1+b)^2 * ‖deriv g 0‖ - dist (g 0) z
    by linarith)
  apply d
  apply disk_attracts (z:=z) (mul_pos p u) i
  intro w v
  have y : w ∈ ball (g 0) (b/(1+b)^2 * ‖deriv g 0‖) := mem_ball.mpr (by
    linarith only [mem_ball.mp v,j,dist_triangle_right w (g 0) z])
  obtain ⟨x,m,rfl⟩ := Univalent.round_image h.ana h.inj p.le l y
  rw [h.solves _ (closedBall_subset_ball l m),mem_closedBall,dist_eq_norm,
    add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg u.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp m) u.le

end
end MandelbrotArea.Periods.Renorm.Visits
