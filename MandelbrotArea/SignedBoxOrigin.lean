module

public import MandelbrotArea.SignedBoxBasic

/-!
# The pushed return preserves the primary label
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {m n k : ℕ} {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ}
  {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {τ : ℂ → Fin (m+1)}

public theorem MarkedBlock.primary_label
    (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : ∀ a ∈ markSet m x P (8*(m+1)), (P ∘ quad x)^[8*(m+1)] a =
      (quad x)^[(τ a).val] 0) (i : Fin (m+1)) :
    τ ((quad x)^[i.val] 0) = i := by
  have hi := Nat.le_of_lt_succ i.isLt
  have fixed : (P ∘ quad x)^[8*(m+1)] ((quad x)^[i.val] 0) = (quad x)^[i.val] 0 := by
    rw [d.cycle.iterate_label hi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have label := e ((quad x)^[i.val] 0) ⟨i.val, hi, fixed.symm⟩
  exact Fin.ext (d.cycle.distinct (Nat.le_of_lt_succ (τ _).isLt) hi (label.symm.trans fixed))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
