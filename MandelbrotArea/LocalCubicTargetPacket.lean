module

public import MandelbrotArea.LocalCubicTargetCounts
public import MandelbrotArea.RimReturnGapArea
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
# Counting complex derivatives in one interval of times
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

namespace Grouping
variable {I : Finset ℕ} {z₀ : ℕ → ℂ}
public lemma packet (a : 0 < D) (b : 1 ≤ B)
    (u : ∀ i ∈ I, D ≤ ‖z₀ i‖ ∧ ‖z₀ i‖ ≤ 16*D)
    (t : ∀ i ∈ I, ∀ j ∈ I, i < j → ‖z₀ i‖ ≤ B * dist (z₀ i) (z₀ j)) :
    (I.card : ℝ) ≤ (64*B)^2 := by
  have l : D ≤ 2*B*(16*D) := by linarith only [a,mul_le_mul_of_nonneg_right b a.le]
  have r : 0 ≤ B := zero_le_one.trans b
  have g := Gap.pack (I:=I) (W:=fun _ ↦ D) (X:=z₀) (by positivity) r
    (fun _ _ ↦ a.le) (fun i v ↦ (u i v).2) (fun _ _ ↦ l)
    (fun i v j w e ↦ by
      rcases lt_or_gt_of_ne e with h|h
      · exact (u i v).1.trans (t i v j w h)
      rw [dist_comm]
      exact (u j w).1.trans (t j w i v h))
  rw [Finset.sum_const,nsmul_eq_mul] at g
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos a)
  exact g.trans_eq (by ring)

/-- The fourth powers give a cover by N annuli of bounded aspect ratio. -/
public lemma annuli (a : 0 < D) (b : 1 ≤ B)
    (u : ∀ i ∈ I, D ≤ ‖z₀ i‖ ∧ ‖z₀ i‖ ≤ (N:ℝ)^4*D)
    (t : ∀ i ∈ I, ∀ j ∈ I, i < j → ‖z₀ i‖ ≤ B * dist (z₀ i) (z₀ j)) :
    (I.card : ℝ) ≤ N*(64*B)^2 := by
  induction N generalizing I with
  | zero =>
    have z : I = ∅ := Finset.eq_empty_of_forall_notMem fun i v ↦ by
      obtain ⟨p,q⟩ := u i v
      norm_num at q
      rw [q,norm_zero] at p
      exact a.not_ge p
    simp [z]
  | succ N ih =>
    let f := fun i ↦ ‖z₀ i‖ ≤ (N:ℝ)^4*D
    let J := I.filter f
    let K := I.filter fun i ↦ ¬f i
    have j := ih (I:=J) (fun i v ↦
      ⟨(u i (Finset.mem_filter.mp v).1).1,(Finset.mem_filter.mp v).2⟩)
      (fun i v l w ↦ t i (Finset.mem_filter.mp v).1 l (Finset.mem_filter.mp w).1)
    have p : 0 < ((N:ℝ)+1)^4*D/16 := by positivity
    have w (i) (h : i ∈ K) :
        ((N:ℝ)+1)^4*D/16 ≤ ‖z₀ i‖ ∧ ‖z₀ i‖ ≤ 16*(((N:ℝ)+1)^4*D/16) := by
      obtain ⟨v,e⟩ := Finset.mem_filter.mp h
      obtain ⟨g,r⟩ := u i v
      rw [Nat.cast_succ] at r
      refine ⟨?_,by linarith only [r]⟩
      rcases N.eq_zero_or_pos with rfl|s
      · norm_num
        linarith only [g,a]
      have q : (1:ℝ) ≤ N := by exact_mod_cast s
      have c := pow_le_pow_left₀ (by positivity)
        (show (N:ℝ)+1 ≤ 2*N by linarith only [q]) 4
      have y : (N:ℝ)^4*D < ‖z₀ i‖ := lt_of_not_ge e
      linarith only [y,mul_le_mul_of_nonneg_right c a.le]
    have k := packet p b w (fun i v l z ↦ t i (Finset.mem_filter.mp v).1 l
      (Finset.mem_filter.mp z).1)
    have l : J.card + K.card = I.card := Finset.card_filter_add_card_filter_not f
    rw [← l,Nat.cast_add,Nat.cast_succ]
    linarith only [j,k]

end Grouping

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
