module

public import MandelbrotArea.ShapeAffine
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
Preventing early returns in the scaled dynamical coordinates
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def lift (H : ↑components) (s : ℂ) :=
  (central H).val + 2*s/slope H

public lemma coord_lift (H : ↑components) (s : ℂ) : coord H (lift H s) = 2*s := by
  rw [coord,lift,add_sub_cancel_left,div_mul_cancel₀ _ (slope_ne H)]

public lemma project_lift (H : ↑components) (s : ℂ) : project H (lift H s) = s := by
  rw [project,coord_lift,mul_div_cancel_left₀ _ two_ne_zero]

public lemma lift_project (H : ↑components) (x : ℂ) : lift H (project H x) = x :=
  project_inj H (project_lift H _)

public lemma lift_analytic (H : ↑components) (s : ℂ) : AnalyticAt ℂ (lift H) s :=
  analyticAt_const.add ((analyticAt_const.mul analyticAt_id).div analyticAt_const (slope_ne H))

public lemma early (m : 0 < ‖dyn c n‖) (p : 0 < T)
    (v : ‖dyn c (n+1)‖ ≤ 2*T)
    (s : ∀ i < n, 1000*T ≤ ‖critical i c‖ * ‖dyn c n‖)
    (g : ‖dyn c n * y‖ ≤ L) (e : L^2 ≤ T)
    (h : 0 < i) (k : i < n+1) :
    500*T ≤ ‖dyn c n * (quad c)^[i] y‖ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have b : quad c y ∈ closedBall c (T/‖dyn c n‖^2) := by
    rw [mem_closedBall,le_div_iff₀ (by positivity),dist_eq_norm,quad,add_sub_cancel_right,
      norm_pow,mul_comm,← mul_pow,← norm_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) g 2).trans e
  have d := (landing m p v s).prior (Nat.lt_of_succ_lt_succ k) b
  rw [← mul_div_assoc,div_le_iff₀ m] at d
  rw [iterate_succ_apply,norm_mul,mul_comm ‖dyn c n‖]
  exact d

public structure Step (H : ↑components) (L ε : ℝ) : Prop where
  regular : ∀ x, ‖project H x‖ ≤ L → dyn x (period H-1) ≠ 0
  approx : ∀ x, ‖project H x‖ ≤ L → ∀ y, ‖phase H x y‖ ≤ L →
    ‖phase H x ((quad x)^[period H] y) - quad (project H x) (phase H x y)‖ ≤ ε
  avoid : ∀ x, ‖project H x‖ ≤ L → ∀ y, ‖phase H x y‖ ≤ L →
    ∀ i, 0 < i → i < period H → L < ‖phase H x ((quad x)^[i] y)‖

public theorem step (o : 0 < ε) (l : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → Step H L ε := by
  let T := L^2 + 2*L + ε
  have t : 0 < T := by unfold T; positivity
  obtain ⟨B,h,m⟩ := model o (show 0 < 2*L by positivity)
  obtain ⟨C,_,j⟩ := clearance (show 0 < 1000*T by positivity)
  refine ⟨max B (max C (4*(2*L))),h.trans_le (le_max_left _ _),?_⟩
  intro H R w k
  obtain ⟨k₁,k₂⟩ := max_le_iff.mp k
  obtain ⟨k₃,k₄⟩ := max_le_iff.mp k₂
  have x₁ (x) (b : ‖project H x‖ ≤ L) : ‖coord H x‖ ≤ 2*L := by
    rw [project,norm_div,Complex.norm_two] at b
    linarith only [b]
  have x₂ (x) (b : ‖project H x‖ ≤ L) : dyn x (period H-1) ≠ 0 :=
    dyn_before_return (w.free _ (mem_ball.mpr
      (by linarith only [small (x₁ x b) k₄,positive w])))
  refine ⟨x₂,?_,?_⟩
  · intro x b y f
    rw [quad,project,← sub_sub]
    exact ((m w k₁).approx x (x₁ x b) y (by linarith only [l,f])).1
  intro x b y f i u v
  have n : period H-1+1 = period H := Nat.sub_add_cancel (period_pos H)
  have q : ‖dyn x (period H-1+1)‖ ≤ 2*T := by
    rw [n]
    refine (norm_le_norm_sub_add _ (coord H x)).trans ?_
    unfold T
    linarith only [(m w k₁).derivative _ (x₁ x b),x₁ x b,l,o,sq_nonneg L]
  have r := small (x₁ x b) k₄
  exact lt_of_lt_of_le (show L < 500*T by unfold T; linarith [sq_nonneg L])
    (early (norm_pos_iff.mpr (x₂ _ b)) t q (fun i hi ↦ (j w k₃ x r i hi).le)
      f (by unfold T; linarith) u (v.trans_le n.ge))

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
