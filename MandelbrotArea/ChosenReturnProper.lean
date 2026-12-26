module

public import MandelbrotArea.ChosenReturnBasic

/-!
# Properness of the chosen quadratic return
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x : ℂ} {V D : Set ℂ} {H : ℂ → ℂ}

public theorem ReturnInverse.proper (d : ReturnInverse x m V H)
    (p : D ⊆ V) (t : IsCompact D) :
    IsCompact (chosenSource x V H ∩ (quad x)^[m+1] ⁻¹' D) := by
  have pre : chosenSource x V H ∩ (quad x)^[m+1] ⁻¹' D =
      squarePre ((fun y => H y - x) '' D) := by
    ext z
    constructor
    · rintro ⟨source, hit⟩
      exact ⟨(quad x)^[m+1] z, hit, sub_eq_iff_eq_add.mpr (d.back source)⟩
    rintro ⟨y, hy, eq⟩
    have e : H y = quad x z := sub_eq_iff_eq_add.mp eq
    refine ⟨⟨y, p hy, e⟩, ?_⟩
    rwa [mem_preimage, d.value (p hy) e.symm]
  rw [pre]
  exact square_compact (t.image_of_continuousOn ((d.reg.continuousOn.mono p).sub continuousOn_const))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
