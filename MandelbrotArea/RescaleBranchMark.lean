module

public import MandelbrotArea.RescaleBranchSpacing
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
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Choosing the moving preimage at the scale of a deep return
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

namespace Branch
open Powers
variable {C L : ℝ}

public structure Mark (c z : ℂ) (n : ℕ) (A B : ℝ) : Prop where
  nonzero : 0 < ‖z‖
  ends : (quad c)^[n+1] z = 0
  derivative : ‖dyn c n‖ * ‖z‖ ≤ A
  last : ‖critical n c‖ ≤ A * ‖z‖
  earlier : ∀ i < n, B*‖z‖ ≤ ‖critical i c‖

public lemma Mark.good (h : Mark c z n A B) (l : A ≤ C) (p : 8000*C ≤ B) :
    Good c z n C :=
  ⟨h.derivative.trans l,h.last.trans (mul_le_mul_of_nonneg_right l h.nonzero.le),
    fun _ k ↦ (mul_le_mul_of_nonneg_right p h.nonzero.le).trans (h.earlier _ k)⟩

public theorem mark (s : c ∉ attracting) (p : 1 ≤ A) (v : ‖dyn c (n+1)‖ ≤ A)
    (u : 1 ≤ B) (h : Contacts.Deep c n (max 8000 (100*B))) :
    ∃ z, Mark c z n (200*A) B ∧ ‖z‖ ≤ 100*‖critical n c‖ := by
  have o := LocalSize.no_zero s n
  have j := norm_pos_iff.mpr o
  obtain ⟨r,F⟩ := Powers.chart o (by norm_num : (1:ℝ) ≤ 8) (weaker h
    (by linarith only [le_max_left (8000:ℝ) (100*B)]))
  have w : 0 < ‖dyn c n‖ :=
    pos_of_mul_pos_right (F.width.trans_eq F.size.symm) F.radius.le
  have g := Motion.floor s (weaker h (by linarith only [le_max_left (8000:ℝ) (100*B)]))
  rw [model,norm_mul] at g
  obtain ⟨x,y,e⟩ : ∃ x ∈ ball c r, (quad c)^[n] x = 0 := by
    apply koebe_quarter' ((iterate_entire c n).mono (subset_univ _))
      ((F.injective le_rfl).mono (ball_subset_ball (by linarith only [F.radius])))
    rw [mem_ball,dist_zero_left,← critical_eq,(state _ _ _).2.deriv]
    change ‖critical n c‖ < r*‖dyn c n‖/4
    linarith only [F.size,j]
  obtain ⟨z,a⟩ := IsAlgClosed.exists_pow_nat_eq (x-c) (by decide : 0 < 2)
  have eq : quad c z = x := by rw [quad,a,sub_add_cancel]
  have l : dist x c = ‖z‖^2 := by rw [← eq,dist_comm,Ramified.offset_sq]
  have k : ‖z‖ ≤ 100*‖critical n c‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ w
    rw [← l]
    linarith only [mul_le_mul_of_nonneg_right (mem_ball.mp y).le w.le,F.size,
      mul_lt_mul_of_pos_right g j,j]
  have d := mul_le_mul_of_nonneg_left k w.le
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at v
  have t : ‖dyn c n‖ * ‖z‖ ≤ 100*A := by linarith only [d,v,p]
  refine ⟨z,⟨?_,?_,by linarith only [t,p],?_,?_⟩,k⟩
  · apply norm_pos_iff.mpr
    intro b
    rw [← eq,b,show quad c 0 = c by simp [quad],← critical_eq] at e
    exact o e
  · rw [iterate_succ_apply,eq,e]
  · have m := (physical_growth (z:=x) ((iterate_entire c n).mono (subset_univ _))
      (F.injective le_rfl) (by linarith only [mem_ball.mp y,F.radius])).1
    rw [e,dist_zero_left,← critical_eq,(state _ _ _).2.deriv,l] at m
    change ‖critical n c‖ ≤ 2*‖z‖^2*‖dyn c n‖ at m
    linarith only [m,mul_le_mul_of_nonneg_right t (norm_nonneg z)]
  intro i L
  linarith only [mul_le_mul_of_nonneg_left k (zero_le_one.trans u),
    weaker h (le_max_right _ _) i L]

end Branch

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
