module

public import MandelbrotArea.RescaleMarginOrbit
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
# Relative change in center distance on a block ending at a record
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

public lemma step_back (u : Low c A (n+1)) (k : 1 ≤ K)
    (w : 1 ≤ K * ‖critical n c‖) : Low c (K*A) n := by
  intro i l
  have t := u i (l.trans (Nat.le_succ _))
  rw [critical_step] at t
  linarith only [mul_le_mul_of_nonneg_left t (zero_le_one.trans k),
    mul_le_mul_of_nonneg_right w (norm_nonneg (dyn c n)),norm_nonneg (dyn c n)]

public lemma from_gain (s : c ∉ attracting) (v : gain c n < δ) :
    proximity c (n-1) < (1+δ)*proximity c n := by
  rwa [gain,sub_lt_iff_lt_add,div_lt_iff₀ (proximity_pos s n),add_comm δ] at v

/-- Over any fixed number of steps ending in a derivative record,
the nearest center distance has vanishing relative change. -/
public theorem backward (s : c ∈ exceptional) (y : ¬Ample c) (m : ℕ)
    (p : 1 ≤ A) (v : 0 < δ) :
    ∀ᶠ n in atTop, Low c A (n+m+1) →
      proximity c (n-1) < (1+δ)*proximity c (n+m) := by
  induction m generalizing A δ with
  | zero => exact (quiet_before s y p v).mono (fun _ h l ↦ from_gain s.2 (h l))
  | succ m ih =>
    have e := half_pos v
    obtain ⟨ε,K,w,k,h⟩ := lower_after_gain s e m
    let β := min ε (δ/2/(1+δ/2))
    have b : 0 < β := lt_min w (by positivity)
    have o : (1+δ/2)*(1+β) ≤ 1+δ := by
      have r : (1+δ/2)*β ≤ δ/2 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
      linarith only [r]
    obtain ⟨N,t⟩ := eventually_atTop.mp (ih p b)
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,eventually_gt_atTop m,
      ih (one_le_mul_of_one_le_of_one_le k p) e] with n a j l u
    intro L
    have g := t (n+1) (by omega)
    rw [Nat.add_sub_cancel,show n+1+m=n+m.succ by omega] at g
    have r : proximity c n < (1+ε)*proximity c (n+m.succ) :=
      (g L).trans_le (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (min_le_left _ _)) (proximity_pos s.2 _).le)
    have d : proximity c (n-1) < (1+δ/2)*proximity c n := by
      rcases lt_or_ge (gain c n) (δ/2) with q|q
      · exact from_gain s.2 q
      have M := step_back L k (h j l q r.le)
      exact (u M).trans_le (mul_le_mul_of_nonneg_left (proximity_mono c (by omega))
        (by positivity))
    refine d.trans_le ((mul_le_mul_of_nonneg_left (g L).le (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right o (proximity_pos s.2 _).le

end Margins

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
