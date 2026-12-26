module

public import MandelbrotArea.ActiveMassBasic

/-!
# A common density for all active sheets of one strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx ι : Type} {B : Layout Idx} {i : Idx} {x : ℂ} {n : ℕ}
  {P : ℂ → ℂ} {R : ℝ} {Φ : ι → ℂ → ℂ} [Fintype ι]

public theorem pay_family (g : AnchoredBand B i x n P R)
    (A : Layout Idx) (h : ℕ) (m₀ : Disjoint B.region (rawPost x n))
    (l : ∀ j, OverStrip B i x n (Φ j))
    (p₀ : ∀ F, OverStrip B i x n F → ∀ z ∈ band 1, ∃ j, Φ j z = F z) :
    ∃ ρ, StripCost ρ (∑ j, volume.real (g.active A h (Φ j))) ∧ g.pays A h ρ := by
  choose V cost bound using fun j => (l j).active_cost g A h
  obtain ⟨total, major⟩ := StripCost.sum (r := fun j => volume.real (g.active A h (Φ j))) cost
  refine ⟨_, total, ?_⟩
  intro F d z hz
  exact OverStrip.transfer_active (ρ := fun y => ∑ j, V j y) g A h m₀ l p₀
    (fun j w hw => (bound j w hw).trans (major j (Φ j w))) d hz

end MandelbrotArea.Periods.Renorm.Coverage.Surface
