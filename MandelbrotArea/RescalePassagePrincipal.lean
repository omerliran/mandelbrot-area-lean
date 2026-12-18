module

public import MandelbrotArea.RescalePassagePrice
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Coherent logarithms when the earlier preimages are far away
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

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

public lemma same (a : dist x y ≤ 2) (h : ‖y‖ ≤ M)
    (e : dist (exp x) (exp y) < Real.exp (-M)/4) : dist x y < 1 := by
  rw [dist_eq_norm] at a ⊢
  have j := abs_le.mp ((Complex.abs_im_le_norm (x-y)).trans a)
  have k := Complex.log_exp (x:=x-y) (by linarith only [j.1,Real.pi_gt_three])
    (by linarith only [j.2,Real.pi_gt_three])
  have v : ‖exp (x-y)-1‖ ≤ 1/2 := by
    rw [Complex.exp_sub,div_sub_one (Complex.exp_ne_zero _),norm_div,← dist_eq_norm,
      div_le_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _))]
    linarith only [e,(pole_bounds h).1,Real.exp_pos (-M)]
  have z := Complex.norm_log_one_add_half_le_self v
  rw [add_sub_cancel,k] at z
  linarith only [v,z]

public lemma direct (h : ∀ z ∈ U, 2*dist w c < dist z c) :
    ∃ S : Set ℂ, Coherent S 1 (Real.exp (-1)/4) ∧ ChartLogs c w S U := by
  let S := closedBall (0:ℂ) 1
  refine ⟨S,⟨mem_closedBall_self zero_le_one,
    fun _ v ↦ mem_closedBall_zero_iff.mp v,?_⟩,?_⟩
  · intro x t y j e
    apply (same _ (mem_closedBall_zero_iff.mp j) e).le
    linarith only [mem_closedBall.mp t,mem_closedBall.mp j,dist_triangle_right x y 0]
  intro z t
  have r : 0 < dist z c := lt_of_le_of_lt (by positivity) (h _ t)
  let v := -(w-c)/(z-c)
  have u : ‖v‖ ≤ 1/2 := by
    unfold v
    rw [norm_div,norm_neg,← dist_eq_norm,← dist_eq_norm,div_le_iff₀ r]
    linarith only [h _ t]
  have V : 1+v ≠ 0 := by
    intro g
    have d : v = -1 := by linear_combination g
    rw [d,norm_neg,norm_one] at u
    norm_num at u
  refine ⟨Complex.log (1+v),mem_closedBall_zero_iff.mpr
    ((Complex.norm_log_one_add_half_le_self u).trans (by linarith only [u])),?_⟩
  rw [Complex.exp_log V,sub_add_cancel_left]
  unfold v
  rw [neg_div,neg_neg,div_mul_cancel₀ _ (sub_ne_zero.mpr (dist_pos.mp r))]

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
