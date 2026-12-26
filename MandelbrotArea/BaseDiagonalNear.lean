module

public import MandelbrotArea.BaseDiagonalBasic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.UnitInterval

/-!
# Trimming near a fixed endpoint of a homotopy

Compactness in the homotopy parameter gives a common interval
of admissible trim times.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {c : ℂ} {V : Set ℂ}

public theorem all_close (H : I × I → ℂ) (h : Continuous H)
    (e : ∀ s, H (s,1) = c) (k : V ∈ 𝓝 c) :
    ∀ᶠ v in 𝓝[<] (1:I), ∀ s, H (s,v) ∈ V := by
  have close : ∀ᶠ v in 𝓝 (1:I), ∀ s ∈ (univ : Set I), H (s,v) ∈ V := by
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    intro s _
    apply ((h.comp continuous_swap).tendsto (1,s)).eventually
    change V ∈ 𝓝 (H (s,1))
    rwa [e]
  exact (close.filter_mono nhdsWithin_le_nhds).mono fun _ u s ↦ u s (mem_univ _)

public theorem near_end_open : ∀ᶠ t in 𝓝[<] (1:I), t ≠ 0 ∧ t ≠ 1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:I) < 1)),
    self_mem_nhdsWithin] with t l r
  exact ⟨(show 0 < t from l).ne',(show t < 1 from r).ne⟩

public theorem near_end_exists (p : I → Prop) (e : ∀ᶠ t in 𝓝[<] (1:I), p t) : ∃ t, p t := by
  have : (𝓝[<] (1:I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,zero_lt_one⟩
  exact e.exists

end MandelbrotArea.Periods.Renorm.Coverage.Windows
