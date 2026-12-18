module

public import MandelbrotArea.RescaleMarginEdge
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
# Transferring a normalized lower bound when no new center is much closer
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

public lemma from_inside (b : 0 < B) (p : 0 < d) (o : 0 < β) (v : β ≤ 1)
    (w : 0 < α) (r : d ≤ (1+β/2)*R)
    (u : AnalyticOnNhd ℂ f (ball c d)) (h : ∀ z ∈ ball c d, ‖f z‖ ≤ B)
    (t : ∀ z ∈ ball c R, f z ≠ 0)
    (e : x ∈ closedBall c ((1-β)*d)) (l : α/2 ≤ ‖f x‖) :
    B+1 ≤ Punctures.cost (4/β) (max 1 (2*(B+1)/α))*‖f c‖ := by
  let D := (1-β/2)*d
  have U : 0 < D := mul_pos (by linarith) p
  have s : D ≤ d := mul_le_of_le_one_left p.le (by linarith)
  have k : D ≤ R := by
    have a := mul_le_mul_of_nonneg_left r (show 0 ≤ 1-β/2 by linarith)
    have y : 0 < R := pos_of_mul_pos_right (p.trans_le r) (by positivity)
    unfold D
    linarith only [a,mul_nonneg (sq_nonneg β) y.le]
  have f₀ : Omits (fun z ↦ f z/((B+1:ℝ):ℂ)) c D := by
    have j := Complex.ofReal_ne_zero.mpr (by positivity : B+1 ≠ 0)
    refine ⟨fun z m ↦ (u _ (ball_subset_ball s m)).div analyticAt_const j,
      fun z m ↦ div_ne_zero (t _ (ball_subset_ball k m)) j,?_⟩
    intro z m y
    have i := h _ (ball_subset_ball s m)
    rw [(div_eq_one_iff_eq j).mp y,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at i
    linarith
  have c₀ : Core c D ((1-β)*d) (β/2*d) (4/β) := by
    refine ⟨by positivity,by unfold D;linarith,?_⟩
    rw [show β/2*d*(4/β)=2*d by field_simp; norm_num]
    linarith only [mul_pos o p]
  have j : ‖(f x/((B+1:ℝ):ℂ))⁻¹‖ ≤ max 1 (2*(B+1)/α) := by
    rw [norm_inv,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_div]
    apply le_trans _ (le_max_right _ _)
    rw [div_le_div_iff₀ (by linarith only [l,w]) w]
    linarith only [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ B+1)]
  have J := c₀.apply e (mem_closedBall_self (mul_nonneg (sub_nonneg.mpr v) p.le))
    f₀.inv (le_max_left _ _) j
  rwa [norm_inv,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_div,
    div_le_iff₀ (norm_pos_iff.mpr (t _ (ball_subset_ball k (mem_ball_self U))))] at J

end Margins

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
