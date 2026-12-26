module

public import MandelbrotArea.ReturnWidthBasic

/-!
# Low target bands lift near the full quadratic preimage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx Jdx : Type} {S : Layout Idx} {T : Layout Jdx} {K : Set ℂ}
  {j : Jdx} {c : ℂ} {g : ℂ → ℂ}

public theorem RootStrip.approaches (d : RootStrip S T c j g)
    (e : quad c '' K = T.island j) :
    Approaches g (K ∪ (Neg.neg ⁻¹' K)) := by
  intro V o m
  have a : IsOpenMap (quad c) := iterate_open c 1
  have b : K ⊆ V ∩ (Neg.neg ⁻¹' V) := by
    intro x i
    exact ⟨m (.inl i),m (.inr (show -(-x) ∈ K by rwa [neg_neg]))⟩
  obtain ⟨δ,p,h⟩ := T.approaches j _ (a _ (o.inter (o.preimage continuous_neg)))
    (e ▸ image_mono b)
  refine ⟨min δ 1,lt_min p one_pos,?_⟩
  intro z i
  obtain ⟨x,k,l⟩ := h (band_thin (min_le_left _ _) i)
  have r := (d.over z (band_thin (min_le_right _ _) i)).trans l.symm
  rw [quad,quad,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at r
  rcases r with r|r
  · rw [r]
    exact k.1
  · rw [r]
    exact k.2

end MandelbrotArea.Periods.Renorm.Coverage.Surface
