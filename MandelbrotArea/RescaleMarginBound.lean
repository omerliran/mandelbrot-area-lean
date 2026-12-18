module

public import MandelbrotArea.RescaleShifted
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
# Critical values stay bounded across a fixed improvement in center distance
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

public lemma critical_omits (u : clear c R n) (v : 0 < j) (h : j < n) :
    Omits (fun t ↦ critical j t/t) c R := by
  have o (z) (d : z ∈ ball c R) : z ≠ 0 := u z d 0 (by omega)
  refine ⟨fun z d ↦ ((critical_entire j).analyticAt z).div analyticAt_id (o z d),
    fun z d ↦ div_ne_zero (u z d j h) (o z d),?_⟩
  intro z d b
  have y := (div_eq_one_iff_eq (o z d)).mp b
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  rw [critical,add_eq_right] at y
  exact (u z d i (by omega)) (sq_eq_zero_iff.mp y)

public lemma short_bound (s : c ∈ exceptional) (v : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n j : ℕ} {d : ℝ}, 0 < d →
      clear c ((1+2*η)*d) n → 0 < j → j < n →
      ∀ z ∈ ball c ((1+η)*d), ‖critical j z‖ ≤ B := by
  have m : 0 < ‖c‖ := norm_pos_iff.mpr (LocalSize.no_zero s.2 0)
  let L := 2*(1+η)/η
  let A := max 1 (2/‖c‖)
  have y := cost_one (le_max_left 1 (2/‖c‖)) L
  refine ⟨Punctures.cost L A * 4,by have : 1 ≤ Punctures.cost L A := y;positivity,?_⟩
  intro n j d p h a b z e
  have f : Core c ((1+2*η)*d) ((1+η)*d) (η*d) L := by
    refine ⟨by positivity,by exact le_of_eq (by ring),?_⟩
    unfold L
    exact le_of_eq (by field_simp)
  have k := critical_omits h a b
  have w : ‖critical j c/c‖ ≤ A := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (critical_bound s.1 j) m.le).trans (le_max_right _ _)
  have g := f.apply (mem_closedBall_self (by positivity)) (ball_subset_closedBall e) k
    (le_max_left _ _) w
  have q : (1+2*η)*d ≤ ‖c‖ := by
    by_contra! t
    exact h 0 (by rwa [mem_ball,dist_zero_left]) 0 (by omega) rfl
  have o : z ≠ 0 := h z (f.inside (ball_subset_closedBall e)) 0 (by omega)
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr o)] at g
  apply g.trans
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans y)
  have t : ‖c‖ ≤ 2 := critical_bound s.1 0
  have r := norm_sub_norm_le z c
  rw [← dist_eq_norm] at r
  linarith only [r,t,q,mem_ball.mp e,mul_pos v p]

public lemma after_bound (s : c ∈ exceptional) (v : 0 < η) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} {d : ℝ}, 2 ≤ n → 0 < d →
      clear c ((1+2*η)*d) n → ∀ z ∈ ball c ((1+η)*d), ‖critical (n+m) z‖ ≤ B := by
  have cap (n : ℕ) (d) (h : 2 ≤ n) (p : 0 < d) (k : clear c ((1+2*η)*d) n)
      (z) (r : z ∈ ball c ((1+η)*d)) : ‖z‖ ≤ 4 := by
    have q : (1+2*η)*d ≤ ‖c‖ := by
      by_contra! t
      exact k 0 (by rwa [mem_ball,dist_zero_left]) 0 (by omega) rfl
    have t : ‖c‖ ≤ 2 := critical_bound s.1 0
    have e := norm_sub_norm_le z c
    rw [← dist_eq_norm] at e
    linarith only [q,t,e,mem_ball.mp r,mul_pos v p]
  induction m with
  | zero =>
    obtain ⟨B,o,g⟩ := short_bound s v
    refine ⟨B^2+4,by positivity,?_⟩
    intro n d h p k z r
    have e := g p k (by omega : 0 < n-1) (by omega) z r
    rw [Nat.add_zero,← Nat.sub_add_cancel (by omega : 1 ≤ n),critical]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) e _) (cap n d h p k z r)
  | succ m ih =>
    obtain ⟨B,_,g⟩ := ih
    refine ⟨B^2+4,by positivity,?_⟩
    intro n d h p k z r
    rw [← Nat.add_assoc,critical]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (g h p k z r) _) (cap n d h p k z r)

end Margins

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
