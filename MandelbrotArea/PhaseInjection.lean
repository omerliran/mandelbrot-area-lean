module

public import MandelbrotArea.ChainPhase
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
# Injective disks along a chain

Comparable moduli at all intermediate times keep the images of
one smaller disk away from their negatives. This gives injectivity
even at the last step.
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

public lemma inject_of_side (h : ∀ i < n, ∀ z ∈ ball y R, ∀ w ∈ ball y R,
    (quad c)^[i] z ≠ -(quad c)^[i] w) :
    InjOn ((quad c)^[n]) (ball y R) := by
  induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    intro z a w b e
    rw [iterate_succ_apply',iterate_succ_apply',quad,quad,add_left_inj,
      sq_eq_sq_iff_eq_or_eq_neg] at e
    exact ih (fun i l ↦ h i (by omega)) a b (e.resolve_right (h _ (Nat.lt_succ_self _) _ a _ b))

public lemma phase_change (p : 0 < R) (k : 1 ≤ B)
    (a : AnalyticOnNhd ℂ f (ball y R))
    (h : ∀ z ∈ ball y R, ‖f z‖ ≤ B*‖f y‖)
    (v : z ∈ ball y (R/(4*B))) : 2*dist (f z) (f y) ≤ ‖f y‖ := by
  have m := one_pos.trans_le k
  have l := (lt_div_iff₀ (by positivity : 0 < 4*B)).mp (mem_ball.mp v)
  have s : MapsTo f (ball y R) (closedBall (f y) (2*B*‖f y‖)) := by
    intro w t
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    linarith only [h _ t,mul_le_mul_of_nonneg_right k (norm_nonneg (f y))]
  have t := Complex.dist_le_div_mul_dist_of_mapsTo_ball a.differentiableOn s
    (show z ∈ ball y R from mem_ball.mpr (by
      linarith only [l,mul_le_mul_of_nonneg_left k (dist_nonneg (x:=z) (y:=y)),
        dist_nonneg (x:=z) (y:=y)]))
  rw [div_mul_eq_mul_div,le_div_iff₀ p] at t
  apply le_of_mul_le_mul_right _ p
  linarith only [t,mul_le_mul_of_nonneg_left l.le (norm_nonneg (f y))]

public theorem inject_of_moduli (p : 0 < R) (k : 1 ≤ B)
    (v : ∀ i < n, (quad c)^[i] y ≠ 0)
    (h : ∀ i < n, ∀ z ∈ ball y R, ‖(quad c)^[i] z‖ ≤ B * ‖(quad c)^[i] y‖) :
    InjOn ((quad c)^[n]) (ball y (R/(4*B))) := by
  apply inject_of_side
  intro i l z a w b e
  have t {v} := phase_change (z:=v) p k ((iterate_entire c i).mono (subset_univ _)) (h _ l)
  have u := t a
  have d := t b
  rw [e,dist_eq_norm,neg_sub_left,norm_neg,add_comm] at u
  rw [dist_eq_norm] at d
  have q := norm_sub_le ((quad c)^[i] w + (quad c)^[i] y)
    ((quad c)^[i] w - (quad c)^[i] y)
  rw [show ∀ a b : ℂ, a+b-(a-b) = 2*b from fun a b ↦ by ring,
    norm_mul,Complex.norm_two] at q
  linarith only [q,u,d,norm_pos_iff.mpr (v _ l)]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
