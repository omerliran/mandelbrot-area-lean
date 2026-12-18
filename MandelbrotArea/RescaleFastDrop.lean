module

public import MandelbrotArea.RescaleMatchedAvoid
public import MandelbrotArea.RescaleLongWindow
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
# Consequences for the entire change in distance up to twice the period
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

/-- A change over a block, measured by a multiplicative factor. -/
public lemma center_block (s : c ∉ attracting) (p : 0 < δ)
    (d : (1+δ)*proximity c (n+1+m) ≤ proximity c n) :
    ∃ (a : ℂ) (j : ℕ), j ≤ m ∧ critical (n+(j+1)) a = 0 ∧
      (1+δ)*dist a c ≤ proximity c n := by
  let G := closest c (n+1+m)
  have e : period G ≤ n+1+m+1 := (closest_spec c _).1
  have r : n+1 < period G := by
    by_contra! u
    have j : proximity c n ≤ proximity c (n+1+m) := (closest_spec c n).2 G u
    linarith only [d,j,mul_pos p (proximity_pos s (n+1+m))]
  refine ⟨(central G).val,period G-(n+2),by omega,?_,?_⟩
  · rw [show n+(period G-(n+2)+1) = period G-1 by omega]
    exact (central_hit G).hit
  rw [dist_comm]
  exact d

/-- The bound T depends only on the chart parameter and the desired
drop. In particular, T is chosen before the growth threshold K. -/
public theorem fast_drop (p : 0 < δ) (y : 0 < η) (t : η < 1) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ K : ℝ, 0 < K →
      ∀ᶠ i : ℕ in atTop, ∀ {n m : ℕ} {b : ℝ}, Guided c n i b η → m ≤ i →
        (1+δ)*proximity c (i+1+m) ≤ proximity c i →
          ∃ (z : ℂ) (j : ℕ), j ≤ m ∧ (quad c)^[j+1] z = 0 ∧
            (∀ x ∈ zeros c i, ‖z‖^2 ≤ T * dist x c) ∧ Ramified.comparable c z (j+1) T ∧
            K < ‖mulAt c z (j+1)‖ := by
  obtain ⟨_,w⟩ := guide_constants y t
  obtain ⟨T,b,G⟩ := initial_comparison p w
  refine ⟨T,b,?_⟩
  intro c s f K k
  filter_upwards [fast_landing s f p y t k] with i U
  intro n m B g l d
  obtain ⟨a,j,h,e,r⟩ := center_block s p d
  have q := proximity_pos s i
  have v := gap_clear c i
  obtain ⟨W,L,D,X⟩ := U q v r g le_rfl g.short (h.trans l) e
  obtain ⟨J,N⟩ := G s q v r le_rfl (h.trans l) (by
    rintro z ⟨k,u,o⟩
    exact g.shielded k u z o) L D
  exact ⟨_,j,h,L.ends _ (mem_ball_self q),N,J,X⟩

public theorem fast_at_scale (p : 0 < δ) (y : 0 < η) (t : η < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ K : ℝ, 0 < K →
      ∀ᶠ i : ℕ in atTop, ∀ {n m : ℕ} {b : ℝ}, Guided c n i b η → m ≤ i →
        (1+δ)*proximity c (i+1+m) ≤ proximity c i →
          ∃ (z : ℂ) (j : ℕ), j ≤ m ∧ (quad c)^[j+1] z = 0 ∧ ‖z‖ ≤ C*b ∧
            K < ‖mulAt c z (j+1)‖ := by
  obtain ⟨T,o,G⟩ := fast_drop p y t
  let A := 9*(1/η^3)+16
  have v : 1 ≤ A := by unfold A; linarith only [show 0 < 1/η^3 by positivity]
  have w := one_le_mul_of_one_le_of_one_le o v
  refine ⟨_,w,?_⟩
  intro c s f K k
  filter_upwards [G s f K k] with i h
  intro n m b g l d
  obtain ⟨z,j,u,e,Q,_,X⟩ := h g l d
  obtain ⟨x,M⟩ := g.matching (fun _ _ a ↦ s (mem_iUnion.mpr ⟨_,a⟩))
  refine ⟨z,j,u,e,?_,X⟩
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans w) g.pos.le)
  rw [mul_pow]
  apply (Q x ⟨i,le_rfl,M.zero⟩).trans
  apply (mul_le_mul_of_nonneg_left M.close (zero_le_one.trans o)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ w (by decide : 2 ≠ 0)) (sq_nonneg _)

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
