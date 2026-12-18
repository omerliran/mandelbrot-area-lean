module

public import MandelbrotArea.RescaleSignedSamples
public import MandelbrotArea.RescaleLimit
public import MandelbrotArea.DeepTrap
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
# The preceding preimages at a deep return of bounded derivative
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

namespace Powers
variable {C U₀ : ℝ}

public lemma weaker (h : Contacts.Deep c n B) (u : K ≤ B) : Contacts.Deep c n K :=
  fun i l ↦ (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans (h i l)

public lemma chart (o : critical n c ≠ 0) (k : 1 ≤ K) (h : Contacts.Deep c n (1000*K)) :
    ∃ r, DeepLanding c n r (K*‖critical n c‖) := by
  have p := one_pos.trans_le k
  have v := norm_pos_iff.mpr o
  have u := norm_pos_iff.mpr (dyn_before_return (a:=c) (n:=n) (fun i l g ↦ by
    have t := h i l
    rw [g,norm_zero] at t
    exact (show 0 < 1000*K*‖critical n c‖ by positivity).not_ge t))
  refine ⟨K*‖critical n c‖/‖dyn c n‖,by positivity,by positivity,div_mul_cancel₀ _ u.ne',
    le_mul_of_one_le_left v.le k,?_⟩
  intro i l
  rw [← mul_assoc]
  exact h i l

/-- A disk of any prescribed size in squared critical coordinates is
free from earlier preimages, for a sufficiently deep return. -/
public lemma early (o : critical n c ≠ 0) (p : 1 ≤ A) (b : 1 ≤ B)
    (u : ‖dyn c (n+1)‖ ≤ A) (h : Contacts.Deep c n (1000*(A*B)))
    (i : ℕ) (l : i < n) (t : (quad c)^[i] x = 0) :
    B*‖critical n c‖^2 < dist x c := by
  obtain ⟨r,F⟩ := chart o (one_le_mul_of_one_le_of_one_le p b) h
  have v := norm_pos_iff.mpr o
  have y : 0 < ‖dyn c n‖ :=
    pos_of_mul_pos_right (F.width.trans_eq F.size.symm) F.radius.le
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at u
  have d : B*‖critical n c‖^2 ≤ r := by
    apply le_of_mul_le_mul_right _ y
    rw [F.size]
    linarith only [F.width,mul_le_mul_of_nonneg_right u (show 0 ≤ B*‖critical n c‖ by
      have := one_pos.trans_le b; positivity)]
  by_contra! j
  have e := F.prior l (mem_closedBall.mpr (j.trans d))
  rw [t,norm_zero] at e
  linarith only [F.width,e]

public lemma shield (s : c ∉ attracting) (p : 1 ≤ A)
    (u : ‖dyn c (n+1)‖ ≤ A) (h : Contacts.Deep c n (1000*A))
    (x : ℂ) (l : x ∈ zeros c n) :
    ‖critical n c‖^2 ≤ A*dist x c := by
  have o := LocalSize.no_zero s n
  have a := one_pos.trans_le p
  have b := norm_pos_iff.mpr o
  obtain ⟨i,v,t⟩ := l
  by_cases k : i < n
  · have y := early o p le_rfl u (by simpa) i k t
    rw [one_mul] at y
    exact y.le.trans (le_mul_of_one_le_left dist_nonneg p)
  obtain rfl := v.antisymm (le_of_not_gt k)
  obtain ⟨r,F⟩ := chart o p h
  have m : 0 < ‖dyn c i‖ :=
    pos_of_mul_pos_right (F.width.trans_eq F.size.symm) F.radius.le
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at u
  by_cases e : x ∈ closedBall c r
  · have G := (physical_growth (z:=x) ((iterate_entire c i).mono (subset_univ _))
      (F.injective le_rfl) (by linarith only [mem_closedBall.mp e,F.radius])).1
    rw [t,dist_zero_left,← critical_eq,(state c c _).2.deriv] at G
    change ‖critical i c‖ ≤ 2*dist x c*‖dyn c i‖ at G
    linarith only [mul_le_mul_of_nonneg_right G b.le,mul_le_mul_of_nonneg_right u
      (dist_nonneg (x:=x) (y:=c))]
  have L : r < dist x c := lt_of_not_ge fun g ↦ e (mem_closedBall.mpr g)
  apply (show ‖critical i c‖^2 ≤ r from ?_).trans (L.le.trans (le_mul_of_one_le_left dist_nonneg p))
  apply le_of_mul_le_mul_right _ m
  rw [F.size]
  linarith only [F.width,mul_le_mul_of_nonneg_right u b.le]

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
