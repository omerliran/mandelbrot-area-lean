module

public import MandelbrotArea.LocalCubicRateDelayed
public import MandelbrotArea.RescaleBarrierContact
public import MandelbrotArea.RescaleFactorExclude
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
# Propagation of a derivative ceiling from a lower bound along a continuum
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Rescaling Rescaling.Span Schottky Punctures Punctures.Contacts
variable {a : ℂ} {L K : ℝ} {S : Set ℂ}

public theorem walk (_l : 1 ≤ L) (b : 0 < B) (v : 1 ≤ A) :
    ∃ K : ℝ, A ≤ K ∧ ∀ {S : Set ℂ} {c : ℂ} {D : ℝ} {n : ℕ},
      0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S → c ∈ S →
      (∀ y ∈ S, ∀ z ∈ ball y (2*D), 1 ≤ B * ‖dyn z n‖) →
      ‖dyn c n‖ ≤ A → ∀ x ∈ S, ‖dyn x n‖ ≤ K := by
  obtain ⟨j,H⟩ := Circuit.reach L
  suffices ∀ i, ∃ K : ℝ, A ≤ K ∧ ∀ {S : Set ℂ} {c x : ℂ} {D : ℝ} {n : ℕ},
      0 < D → (∀ y ∈ S, ∀ z ∈ ball y (2*D), 1 ≤ B * ‖dyn z n‖) →
      ‖dyn c n‖ ≤ A → Circuit.linked S D c i x → ‖dyn x n‖ ≤ K by
    obtain ⟨K,k,U⟩ := this j
    exact ⟨K,k,fun p Z h e w t _ q ↦ U p w t (H h e q p Z)⟩
  intro i
  induction i with
  | zero =>
    refine ⟨A,le_rfl,?_⟩
    intro S c x D n _ _ w h
    rwa [show x = c from h]
  | succ i ih =>
    obtain ⟨T,t,F⟩ := ih
    let U := Real.exp (2*Real.log (B*T+1)*1)
    have k : 0 < T := one_pos.trans_le (v.trans t)
    refine ⟨max T (U*T),t.trans (le_max_left _ _),?_⟩
    intro S c x D n p w e m
    rcases m with o|⟨y,h,d,o⟩
    · exact (F p w e o).trans (le_max_left _ _)
    have J := F p w e o
    have g : x ∈ ball y (2*D) := mem_ball.mpr (by rw [dist_comm];linarith only [p,d])
    have a := Punctures.Contacts.harnack (by positivity : 0 < 2*D) b
      (lt_add_of_pos_left 1 (mul_pos b k) : 1 < B*T+1)
      (fun z _ ↦ dyn_analytic z n) (w y h)
      ((mul_le_mul_of_nonneg_left J b.le).trans (le_add_of_nonneg_right zero_le_one))
      g (T:=1) (by linarith only [d])
    exact a.trans ((mul_le_mul_of_nonneg_left J (Real.exp_pos _).le).trans (le_max_right _ _))

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
