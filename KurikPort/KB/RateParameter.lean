module

public import KB.RateExponential
public import KB.Physical

/-!
# Exponential decay at any uncovered parameter

The parameter variable is the original coefficient of the quadratic.
The same phase family gives the geometric decay and the record disks.
-/

public section
open Filter
open scoped Topology
open MandelbrotArea.Kurik.Rate

namespace MandelbrotArea.Periods.Renorm.Coverage

theorem uncovered_exponential {c : ℂ} (h : InfiniteReturns c) (hc : ¬ Ample c) :
    c ∈ frontier M ∧ ∃ P : Phases c, P.HasRecords ∧
      ∃ γ : ℝ, 1 < γ ∧ Tendsto (fun n : ℕ => γ ^ n * P.ρ n) atTop (𝓝 0) := by
  obtain ⟨hb, ⟨P⟩⟩ := uncovered_physical h hc
  exact ⟨hb, P, P.hasRecords, P.exponential_radii⟩

end MandelbrotArea.Periods.Renorm.Coverage
