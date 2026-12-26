module

public import MandelbrotArea.VisitWidthBasic

/-!
# Total loss from the two buffers on each lane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {x : ℂ} {h m k : ℕ} {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {s₀ : ℝ}
  {G : ℕ → ℂ → ℂ} {B A : Layout (Fin (m+1))} {Y : ℂ → Finset (List C(I,ℂ))}
  [Fintype (Lane A)] {K₁ : Lane A → Set ℝ}

public theorem SignedLayout.loss (w : SignedLayout A B x P ψ φ s₀ G k)
    (q : ∀ l, volume.real (w.earlySet h Y l) ≤ volume.real (K₁ l) + 20*(poolLimit h:ℝ)) :
    A.trimmedMass (roofExceptions w.roof) (earlyCode w.frames h (visitLimit (2^8) h) Y) ≤
      (∑ l, volume.real (K₁ l)) + (m+1 : ℕ) * (64*(poolLimit h:ℝ)) := by
  have total := Finset.sum_le_sum (s := Finset.univ) fun l _ => q l
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  have bound := Lane.card A
  rw [Fintype.card_fin] at bound
  refine total.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_right bound (show 0 ≤ 20 * (poolLimit h : ℝ) by positivity)).trans_eq
    (by ring)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
