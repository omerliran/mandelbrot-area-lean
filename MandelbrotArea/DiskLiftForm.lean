module

public import MandelbrotArea.DiskLiftBasic
import MandelbrotArea.DiskLiftRigid

/-!
# Fractional linear form of disk automorphisms
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {g : ℂ → ℂ}

/-- Recenter at the preimage of zero, apply the rotation theorem,
and undo the recentering by the same Möbius involution. -/
public theorem fractional (d : DiskMap g disk) :
    ∃ a ∈ disk, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ disk, g z = u * mobius a z := by
  obtain ⟨a,v,e⟩ := d.bij.surjOn center_disk
  have l := mem_ball_zero_iff.mp v
  have chart : DiskMap (g ∘ mobius a) disk :=
    DiskMap.of_bij (Recurrence.turn d.analytic d.bij.injOn v).1
      (d.bij.comp (bijOn_mobius l))
  obtain ⟨u,q,f⟩ := rotation chart (by simpa only [comp_apply,mobius_zero] using e)
  refine ⟨a,v,u,q,fun z p ↦ ?_⟩
  simpa only [comp_apply,mobius_mobius l (mem_ball_zero_iff.mp p)] using
    f _ (mapsTo_mobius l p)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
