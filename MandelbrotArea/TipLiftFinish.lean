module

public import MandelbrotArea.TipLiftBasic

/-!
# Matching the entire final path by one deck transformation
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {v w : C(I,ℂ)} {F Q : I × I → ℂ}

public theorem TipLift.finish (k : TipLift S F v Q)
    (a : ∀ t, w t ∈ disk) (e : ∀ t, F (1,t) = S.proj (w t)) :
    ∃ g : ℂ → ℂ, ClosedDeck S.proj g ∧ ∀ t, Q (1,t) = g (w t) := by
  obtain ⟨g,d,b⟩ := S.cover.closed_transitive S.domain (a 0) (k.inside (1,0))
    ((k.over _).trans (e 0))
  have l : Continuous (fun t : I => Q (1,t)) :=
    k.cont.comp (continuous_const.prodMk continuous_id)
  have r : Continuous (g ∘ w) := d.map.analytic.continuousOn.comp_continuous w.continuous a
  refine ⟨g,d,S.cover.path_unique S.domain l r (fun t => k.inside (1,t))
    (fun t => d.map.bij.mapsTo (a t)) ?_ b.symm⟩
  exact fun t => (k.over (1,t)).trans ((e t).trans (d.over _ (a t)).symm)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
