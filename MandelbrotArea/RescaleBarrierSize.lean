module

public import MandelbrotArea.RescaleCircuitWindow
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
# Return sizes and precritical distances away from the reference parameter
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

namespace Barrier
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S : Set ℂ}

/-- Compare a specified visit to the smallest precritical distance at
a possibly later horizon. -/
@[expose] public def AtScale (a : ℂ) (i n : ℕ) (B : ℝ) : Prop :=
  ∀ z ∈ zeros a n, ‖critical i a‖^2 ≤ B*dist z a

public lemma shield (h : Shielded c n B) : AtScale c n n B := by
  rintro z ⟨i,l,e⟩
  exact h i l z e

public lemma increase (h : AtScale a i n A) (b : A ≤ B) : AtScale a i n B :=
  fun _ e ↦ (h _ e).trans (mul_le_mul_of_nonneg_right b dist_nonneg)

public lemma earlier (s : c ∉ attracting) (d : 0 < D) (l : 1 ≤ L) (v : dist c a ≤ L*D)
    (r : clear a D (n+1)) (t : i ≤ n) :
    ∃ z ∈ zeros a n, dist z a ≤ 32*(L+1)*10^121 * ‖critical i a‖^2 := by
  have w := Clearance.exterior s r d (zero_le_one.trans l) v
  have o : 1/(32*(L+1)) ≤ 1/2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [l])
  obtain ⟨z,⟨j,m,g⟩,a⟩ := Clearance.earlier w (by positivity) o (Nat.lt_succ_of_le t)
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at a
  exact ⟨z,⟨j,Nat.le_of_lt_succ m,g⟩,by rwa [mul_assoc]⟩

public lemma compare (s : c ∉ attracting) (d : 0 < D) (l : 1 ≤ L) (v : dist c a ≤ L*D)
    (r : clear a D (n+1)) (b : 1 ≤ B) (h : AtScale a i n B) (t : j ≤ n) :
    ‖critical i a‖ ≤ (1+B*(32*(L+1)*10^121))*‖critical j a‖ := by
  obtain ⟨z,u,o⟩ := earlier s d l v r t
  have m : 1 ≤ 1+B*(32*(L+1)*10^121) := le_add_of_nonneg_right (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (h _ u).trans
  apply (mul_le_mul_of_nonneg_left o (zero_le_one.trans b)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ m (by decide : 2 ≠ 0)))
    (sq_nonneg _)

public lemma slope (s : c ∉ attracting) (d : 0 < D) (l : 1 ≤ L) (v : dist c a ≤ L*D)
    (r : clear a D (n+1)) (b : 1 ≤ B) (h : AtScale a i n B) (t : i ≤ n) :
    ‖dyn a (i+1)‖ ≤ 256*(1+B*(32*(L+1)*10^121))*B := by
  obtain ⟨Y,e⟩ := nearest d r
  have u := e.nonzero (mem_ball_self d)
  apply free_slope (dist_pos.mpr (sub_ne_zero.mp u)) (by positivity)
    _ (fun _ j ↦ compare s d l v r b h (j.trans t)) (h _ e.member)
  intro z w g
  exact (mem_ball.mp w).not_ge (e.least z ⟨i,t,g⟩)

end Barrier

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
