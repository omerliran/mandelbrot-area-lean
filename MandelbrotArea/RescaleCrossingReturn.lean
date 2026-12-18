module

public import MandelbrotArea.RescaleCrossingCost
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
# Automatic orbit comparison for the complementary preimage of a center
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

open Ramified.Landing.FullPull.Gap

public lemma root_lower (d : ∀ x ∈ zeros c n, s ≤ dist x c)
    (e : (quad c)^[j+1] z = 0) (v : j ≤ n) (l : i < j+1) :
    s ≤ ‖(quad c)^[i] z‖^2 := by
  have y : quad c ((quad c)^[i] z) ∈ zeros c n := by
    refine ⟨j-i,by omega,?_⟩
    rw [← iterate_succ_apply' (quad c),← iterate_add_apply,
      show j-i+(i+1) = j+1 by omega,e]
  have w := d _ y
  rwa [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at w

public lemma automatic (p : 1 ≤ B) (e : (quad c)^[j+1] z = 0) (v : j ≤ n)
    (y : ∀ x ∈ zeros c n, ‖z‖^2 ≤ B*dist x c) :
    Ramified.comparable c z (j+1) B := by
  intro i l
  have o := one_pos.trans_le p
  have d := root_lower (s:=‖z‖^2/B)
    (fun x a ↦ (div_le_iff₀' o).mpr (y x a)) e v l
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact ((div_le_iff₀' o).mp d).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ p (by decide : 2 ≠ 0)) (sq_nonneg _))

/-- The chosen lift is the very one crossing the critical orbit.
Its size relative to its following images is controlled at c. -/
public theorem initial_comparison (p : 0 < δ) (b : 1 ≤ B) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ},
      c ∉ attracting → 0 < R → clear c R (n+1) → (1+δ)*dist a c ≤ R →
      i ≤ n → j ≤ n → (∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ B * dist y c) →
      Pull c R (j+1) W → W a = critical i a →
      Ramified.comparable c (W c) (j+1) T ∧ ∀ y ∈ zeros c n, ‖W c‖^2 ≤ T * dist y c := by
  let H := 1+2/δ
  have t : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have O := ratio_one t b
  have K := cost_one O (2*H)
  refine ⟨_,K,?_⟩
  intro c a R i j n W s P u h l m y w U
  have d : 0 < dist a c := dist_pos.mpr fun e ↦ by
    subst a
    apply LocalSize.no_zero s (i+(j+1))
    rw [← critical_split,← U]
    exact w.ends _ (mem_ball_self P)
  let D := δ/2 * dist a c
  have q : 0 < D := by unfold D;positivity
  let r := dist a c + D
  have v : r+D ≤ R := by unfold r D;linarith only [h]
  have e : r ≤ H*D := by unfold r H D; exact le_of_eq (by field_simp;ring)
  have F : Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have J : a ∈ closedBall c r := mem_closedBall.mpr (le_add_of_nonneg_right q.le)
  have V : c ∈ closedBall c r := mem_closedBall_self (add_pos d q).le
  obtain ⟨Y,basis⟩ := nearest P u
  have A := basis.moved s q v t e le_rfl l b (y _ basis.member)
  obtain ⟨k,o,G⟩ := basis.root
  have N : dist (quad a (W a)) a ≤ ratioBound H B * dist (Y a) a := by
    rw [quad,U,dist_eq_norm (critical i a^2+a),add_sub_cancel_right,norm_pow]
    exact A
  have Q := compare_roots u F m o w.forward G J V O N
  change dist (quad c (W c)) c ≤ _ at Q
  rw [quad,dist_eq_norm (W c ^ 2 + c),add_sub_cancel_right,norm_pow] at Q
  have Y₀ (x) (a : x ∈ zeros c n) := Q.trans
    (mul_le_mul_of_nonneg_left (basis.least _ a) (zero_le_one.trans K))
  exact ⟨automatic K (w.ends c (mem_ball_self P)) m Y₀,Y₀⟩

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
