module

public import MandelbrotArea.LaneDeformBasic

/-!
# Descending a lift through a compact embedding
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {K T : Set ℂ} {P F g : ℂ → ℂ}

public theorem LiftsOn.descend {A : ℂ → ℂ} (c : ContinuousOn A T) (i : InjOn A T)
    (t : IsCompact T) (s : K ⊆ T) (l : LiftsOn P K (g ∘ A) F) :
    ∃ G, LiftsOn P (A '' K) g G := by
  have inv : ContinuousOn (invFunOn A T) (A '' T) := by
    let _ : CompactSpace T := isCompact_iff_compactSpace.mp t
    have emb := (c.domRestrict.isClosedEmbedding i.injective).isEmbedding.isInducing
    have eq : invFunOn A T ∘ T.domRestrict A = Subtype.val :=
      funext fun z => i.leftInvOn_invFunOn z.property
    rw [← range_domRestrict, ← image_univ, emb.continuousOn_image_iff, eq]
    exact continuous_subtype_val.continuousOn
  have back : MapsTo (invFunOn A T) (A '' K) K := by
    rintro _ ⟨z, h, rfl⟩
    rwa [i.leftInvOn_invFunOn (s h)]
  refine ⟨F ∘ invFunOn A T, l.cont.comp (inv.mono (image_mono s)) back,
    l.into.comp back, ?_⟩
  rintro _ ⟨z, h, rfl⟩
  rw [comp_apply, i.leftInvOn_invFunOn (s h)]
  exact l.proj z h

end MandelbrotArea.Periods.Renorm.Coverage.Surface
