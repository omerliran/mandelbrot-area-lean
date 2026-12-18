import SJContext1

namespace MandelbrotArea.Periods
open Filter

def Indifferent (c : ℂ) : Prop :=
  ∃ (q : ℕ) (z : ℂ), 0 < q ∧ (quad c)^[q] z = z ∧ ‖deriv ((quad c)^[q]) z‖ = 1

/-- Only nontrivial renormalizations (period at least two) count. -/
def NoRenormalization (c : ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Renorm.HasReturn c n

def CriticalRecurrent (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖(quad c)^[n] 0‖ < ε

end MandelbrotArea.Periods
