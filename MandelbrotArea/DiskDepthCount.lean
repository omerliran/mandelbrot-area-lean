module

public import MandelbrotArea.DiskDepthBasic

/-!
# Multiplicity through one more marked disk layer
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m h j : ℕ} {D E : ℂ → Set ℂ}

public theorem PullCount.step (u : PullCount m x P h D j)
    (l : DiskLink x P (markSet m x P h) D E) :
    PullCount m x P (h+1) E (j+1) := by
  intro a ha U f
  rw [markSet_succ, mem_preimage] at ha
  have pair := l.lift a ha
  obtain ⟨fin, bound⟩ := u _ ha U f
  obtain ⟨small, count⟩ := pair.count fin
  have sub : E a ∩ ((quad x)^[j+1] ⁻¹' U) ⊆
      E a ∩ (quad x ⁻¹' (D ((P ∘ quad x) a) ∩ ((quad x)^[j] ⁻¹' U))) := by
    intro z hz
    exact ⟨hz.1, pair.onto ▸ mem_image_of_mem (quad x) hz.1, hz.2⟩
  rw [← inter_assoc, inter_self] at count
  refine ⟨small.subset sub, (ncard_le_ncard sub small).trans (count.trans ?_)⟩
  rw [criticalTimes_step, pow_add, mul_comm (2 ^ (criticalTimes _ _ _ _).card), mul_assoc]
  by_cases e : a = 0
  · rw [ite_eq_left e, ite_eq_left e, pow_one]
    exact Nat.mul_le_mul_left 2 bound
  rw [ite_eq_right e, ite_eq_right e, pow_zero]
  exact Nat.mul_le_mul_left 1 bound

end MandelbrotArea.Periods.Renorm.Coverage.Surface
