module

public import MandelbrotArea.ActiveMassBasic

/-!
# A single density for all the anchored strips
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {x : ℂ} {n : ℕ} {P : ℂ → ℂ} {R : ℝ}

public theorem pay_all [Fintype Idx] (g : ∀ i, AnchoredBand B i x n P R)
    (A : Layout Idx) (h c : ℕ) (r : ℝ)
    (w₀ : ∀ i, B.width i ≤ r)
    (t₀ : ∀ i, ∃ ρ, StripCost ρ ((c:ℝ)*(2*B.width i)) ∧ (g i).pays A h ρ) :
    ∃ ρ, StripCost ρ ((Fintype.card Idx:ℝ) * ((c:ℝ)*(2*r))) ∧
      ∀ i, (g i).pays A h ρ := by
  choose ρ cost pays using t₀
  have bound (i : Idx) : StripCost (ρ i) ((c:ℝ)*(2*r)) :=
    (cost i).mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (w₀ i) zero_le_two) (Nat.cast_nonneg c))
  obtain ⟨total, le⟩ := StripCost.sum bound
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  exact ⟨_, total, fun i F d z k => (pays i F d z k).trans (le i (F z))⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
