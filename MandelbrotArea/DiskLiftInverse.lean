module

public import MandelbrotArea.DiskLiftBasic

/-!
# Composition and inversion of disk deck transformations
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {P g h : ℂ → ℂ}

public theorem automorph_comp (d : DiskMap g disk) (k : DiskMap h disk) :
    DiskMap (g ∘ h) disk :=
  DiskMap.of_bij (d.analytic.comp k.analytic k.bij.mapsTo) (d.bij.comp k.bij)

public theorem Deck.inverse (d : Deck P g) : Deck P (invFunOn g disk) := by
  have m := d.map.bij.surjOn.mapsTo_invFunOn
  have b := d.map.bij.invOn_invFunOn
  refine ⟨DiskMap.of_bij d.map.inverse (b.symm.bijOn m d.map.bij.mapsTo),fun z hz => ?_⟩
  exact (d.over _ (m hz)).symm.trans (congrArg P (b.2 hz))

public theorem Deck.comp (d : Deck P g) (k : Deck P h) : Deck P (g ∘ h) :=
  ⟨automorph_comp d.map k.map,fun z hz => (d.over _ (k.map.bij.mapsTo hz)).trans (k.over z hz)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
