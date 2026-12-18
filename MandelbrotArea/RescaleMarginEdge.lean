module

public import MandelbrotArea.RescaleMarginBound
public import MandelbrotArea.RescaleMarginInitial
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
# Moving the reference point slightly toward the base parameter
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Schottky Contacts
namespace Margins
variable {D H G T M α β η : ℝ}

public lemma inward (p : 0 < d) (e : dist a c = d) (y : 0 < η)
    (b : AnalyticOnNhd ℂ f (ball c ((1+η)*d)))
    (h : ∀ z ∈ ball c ((1+η)*d), ‖f z‖ ≤ B) (u : α ≤ ‖f a‖)
    (o : 0 < β) (v : β ≤ 1) (q : β < η) (g : 4*B*β ≤ η*α) :
    ∃ x ∈ closedBall c ((1-β)*d), α/2 ≤ ‖f x‖ := by
  let x := a + (β:ℂ)*(c-a)
  have k : dist x c = (1-β)*d := by
    rw [dist_eq_norm,show x-c = ((1-β:ℝ):ℂ)*(a-c) by unfold x;push_cast;ring,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr v),← dist_eq_norm,e]
  have t : dist x a = β*d := by
    unfold x
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg o.le,← dist_eq_norm,dist_comm,e]
  have s : ball a (η*d) ⊆ ball c ((1+η)*d) :=
    ball_subset_ball' (by linarith only [e])
  have j : x ∈ ball a (η*d) := mem_ball.mpr (t.trans_lt (mul_lt_mul_of_pos_right q p))
  have z : MapsTo f (ball a (η*d)) (closedBall (f a) (2*B)) := by
    intro z r
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith only [h z (s r),h a (s (mem_ball_self (mul_pos y p)))])
  have w := Complex.dist_le_div_mul_dist_of_mapsTo_ball (b.mono s).differentiableOn z j
  have m : dist (f x) (f a) ≤ α/2 := by
    apply w.trans
    rw [t,div_mul_eq_mul_div,div_le_iff₀ (mul_pos y p)]
    linarith only [mul_le_mul_of_nonneg_right g p.le]
  rw [dist_comm,dist_eq_norm] at m
  exact ⟨x,mem_closedBall.mpr k.le,by linarith only [m,u,norm_sub_norm_le (f a) (f x)]⟩

end Margins

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
