module

public import MandelbrotArea.RescalePassageInitial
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
# Transport of a prescribed logarithm on a disk without contacts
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

public theorem normalize (h : Omits f a R) (v : x ∈ ball a R) (e : exp z = f x) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball a R) ∧ F x = z ∧
      ∀ t ∈ ball a R, exp (F t) = f t := by
  obtain ⟨g,b,_,k⟩ := h.ana.exists_log h.nz
  refine ⟨fun t ↦ z+(g t-g x),fun _ u ↦ analyticAt_const.add ((b _ u).sub analyticAt_const),
    by simp,?_⟩
  intro t d
  rw [Complex.exp_add,Complex.exp_sub,← k t d,← k x v,e,mul_div_cancel₀ _ (h.nz _ v)]

public theorem log_bound (H M : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {a x : ℂ} {R r D : ℝ} {F : ℂ → ℂ}, Core a R r D H →
      AnalyticOnNhd ℂ F (ball a R) → (∀ t ∈ ball a R, exp (F t) ≠ 1) →
      x ∈ closedBall a r → ‖F x‖ ≤ M → ∀ y ∈ closedBall a r, ‖F y‖ ≤ T := by
  let v := Punctures.turn 0
  have p : v ≠ 0 := turn_ne _
  have q := norm_pos_iff.mpr p
  let B := max 1 (M/‖v‖)
  have g : 1 ≤ B := le_max_left _ _
  refine ⟨max 1 (Punctures.cost H B*‖v‖),le_max_left _ _,?_⟩
  intro a x R r D F h d e u b y t
  have A : Omits (fun z ↦ F z/v) a R := by
    refine ⟨fun z j ↦ (d z j).div analyticAt_const p,?_,?_⟩
    · intro z j
      apply div_ne_zero _ p
      intro w
      exact e _ j (by rw [w,Complex.exp_zero])
    intro z j k
    exact e _ j (by rw [(div_eq_one_iff_eq p).mp k];exact turn_exp _)
  have W := h.apply u t A g
    (by rw [norm_div];exact (div_le_div_of_nonneg_right b q.le).trans (le_max_right _ _))
  rw [norm_div,div_le_iff₀ q] at W
  exact W.trans (le_max_right _ _)

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
