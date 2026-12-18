module

public import MandelbrotArea.RescaleGuidedCrossing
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
# Excluding the particular branches supplied by the inverse chart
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

public theorem matched_avoid (s : c ∉ attracting) (f : ¬Ample c)
    (p : 0 < δ) (y : 0 < η) (t : η < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {a : ℂ} {i m : ℕ} {R b : ℝ} {Z : ℂ → ℂ},
      0 < R → clear c R (n+1) → (1+δ)*dist a c ≤ R →
      Guided c m i b η → i ≤ n → n < m → Pull c R i Z →
      Matched c (Z c) i b η → Z a ≠ critical (i+1) a := by
  let K := 2*(1+(9*(1/η^3)+16))*((8192*Univalent.stretch (1-η)^2)/η^4)
  have j := stretch_one y t
  have u := one_pos.trans_le j
  have k : 0 < K := by unfold K;positivity
  filter_upwards [guided_unbounded s f p y t k] with n h
  intro a i m R b Z q v e g l o F M E
  have H : a ∈ ball c R := mem_ball.mpr (lt_of_not_ge fun C ↦ by
    have S := mul_pos p (q.trans_le C)
    linarith only [e,S,C])
  obtain ⟨W,L,D,U⟩ := lift_through v H l F E
  have B := h q v e g l o l L D
  rw [← U _ (mem_ball_self q)] at M
  exact B.not_ge (M.opening g rfl).2.2.2

/-- This branch is defined over the entire open disk avoiding all
centers through period i+1. Its image misses the next critical value
on any prescribed smaller concentric disk, for all late returns. -/
public theorem avoided_samples :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ c : ℂ, InfiniteReturns c → ¬Ample c →
      ∀ δ r : ℝ, 0 < δ → 0 < r →
        ∃ᶠ i in atTop, ‖critical i c‖ < r ∧
          ∃ m b Z, Guided c m i b η ∧ Pull c (proximity c i) i Z ∧
            Matched c (Z c) i b η ∧ ∀ a, (1+δ)*dist a c ≤ proximity c i →
              Z a ≠ critical (i+1) a := by
  obtain ⟨_,η,_,y,t,G⟩ := guided_samples
  refine ⟨η,y,t,?_⟩
  intro c u f δ r p v
  have s := u.exceptional_mem.2
  apply ((G _ u _ v).and_eventually (matched_avoid s f p y t)).mono
  rintro i ⟨⟨L,m,b,_,g⟩,h⟩
  have w := proximity_pos s i
  have J := gap_clear c i
  obtain ⟨x,M⟩ := g.matching (fun _ _ a ↦ s (mem_iUnion.mpr ⟨_,a⟩))
  obtain ⟨Z,F,rfl⟩ := Punctures.extend J (mem_ball_self w) (Nat.le_succ i) M.zero
  exact ⟨L,m,b,Z,g,F,M,fun a e ↦ h w J e g le_rfl g.short F M⟩

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
