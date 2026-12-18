module

public import MandelbrotArea.RescaleTrackedDisk
public import MandelbrotArea.PhaseCrossing
public import MandelbrotArea.RimReturnGapOpening
public import MandelbrotArea.RamifiedCriterion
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
# Uniform ratio and derivative at a contact with the final inverse orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

/-- The derivative of a ratio at a coincidence. -/
public lemma crossing_deriv (q : 0 < D)
    (u : AnalyticOnNhd ℂ f (ball a D)) (v : AnalyticOnNhd ℂ g (ball a D))
    (h : ∀ x ∈ ball a D, g x ≠ 0)
    (w : ∀ x ∈ ball a D, ‖f x‖ ≤ K * ‖g x‖)
    (e : f a = g a) :
    ‖deriv f a - deriv g a‖ * D ≤ (K+1) * ‖f a‖ := by
  let F (x : ℂ) := f x / g x
  have m := mem_ball_self (x:=a) q
  have b := h a m
  have H : AnalyticOnNhd ℂ F (ball a D) := fun x t ↦ (u _ t).div (v _ t) (h x t)
  have M : MapsTo F (ball a D) (closedBall (F a) (K+1)) := by
    intro x t
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    apply (norm_sub_le _ _).trans
    unfold F
    rw [e,div_self b,norm_one,norm_div]
    exact add_le_add_left ((div_le_iff₀ (norm_pos_iff.mpr (h x t))).mpr (w x t)) 1
  have J : deriv F a = (deriv f a - deriv g a) / g a := by
    unfold F
    rw [((u _ m).differentiableAt.hasDerivAt.fun_div
      (v _ m).differentiableAt.hasDerivAt b).deriv,e]
    field_simp
  have S := Complex.norm_deriv_le_div_of_mapsTo_ball H.differentiableOn M q
  rw [J,norm_div,div_le_div_iff₀ (norm_pos_iff.mpr b) q] at S
  rwa [e]

public lemma Nearest.short_ratio (basis : Nearest c R n Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : dist x c + D ≤ r) (l : i ≤ n) (b : 1 ≤ B)
    (u : ‖critical i c‖^2 ≤ B*dist (Y c) c)
    (m : j ≤ n) (w : Pull c R (j+1) W) :
    ‖critical i x‖ ≤ (ratioBound H B * Punctures.cost (2*H) 1) * ‖W x‖ := by
  have C : Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have U : x ∈ closedBall c r := mem_closedBall.mpr (by linarith only [h,q])
  have J := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp U))
  have y := basis.moved s q v t e h l b u
  obtain ⟨k,o,g⟩ := basis.root
  have d : dist (Y x) x ≤ Punctures.cost (2*H) 1 * ‖W x‖^2 := by
    have Z := compare_roots basis.free C o m g w.forward J U le_rfl
      (by rw [one_mul]; exact basis.least _ ⟨j,m,w.forward.ends _ (C.inside J)⟩)
    change _ ≤ _ * dist (quad x (W x)) x at Z
    rwa [quad,dist_eq_norm (W x ^ 2 + x),add_sub_cancel_right,norm_pow] at Z
  have V := ratio_one t b
  have P := one_le_mul_of_one_le_of_one_le V (cost_one le_rfl (2*H))
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans P) (norm_nonneg _))
  rw [mul_pow]
  exact y.trans ((mul_le_mul_of_nonneg_left d (zero_le_one.trans V)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ P (by decide : 2 ≠ 0)) (sq_nonneg _)))

@[expose] public def angleCost (H B : ℝ) :=
  ratioBound H B * Punctures.cost (2*H) 1 + 1

public lemma angle_pos (t : 1 ≤ H) (b : 1 ≤ B) : 0 < angleCost H B := by
  have v := one_le_mul_of_one_le_of_one_le (ratio_one t b) (cost_one le_rfl (2*H))
  unfold angleCost
  linarith only [v]

public lemma Nearest.speed (basis : Nearest c R n Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : dist a c + 2*D ≤ r) (l : i ≤ n) (b : 1 ≤ B)
    (u : ‖critical i c‖^2 ≤ B*dist (Y c) c)
    (m : j ≤ n) (w : Pull c R (j+1) W) (p : W a = critical i a) :
    ‖deriv (critical i) a - deriv W a‖ * D ≤ angleCost H B * ‖critical i a‖ := by
  have L : ball a D ⊆ ball c R := ball_subset_ball' (by linarith only [h,q,v])
  apply crossing_deriv q (fun x _ ↦ (critical_entire i).analyticAt x) (w.ana.mono L)
    (fun x y ↦ w.nonzero basis.free (Nat.lt_succ_of_le m) _ (L y)) _ p.symm
  intro x y
  exact basis.short_ratio s q v t e
    (by linarith only [dist_triangle x a c,h,mem_ball.mp y]) l b u m w

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
