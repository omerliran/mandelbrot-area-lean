module

public import MandelbrotArea.SignedBoxBasic

/-!
# One punctured cover for all projected boxes and target pools
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type}

public theorem auxCover_exists [Fintype Idx] (S T : Layout Idx)
    [Fintype (Lane S)] (x : ℂ) (n : ℕ) : ∃ R H, AuxCover S T x n R H := by
  have boxes : IsCompact (⋃ l : Lane S, (quad x)^[n] '' (l.rep.start.chart '' l.rep.box)) :=
    isCompact_iUnion fun l => l.rep.image_compact.image (raw_cont x n)
  have pools : Bornology.IsBounded (⋃ i, T.pool i (2/5)) :=
    Bornology.isBounded_iUnion.mpr fun i => (T.stripEnd i).bounded (t := 2/5) (by norm_num)
  have k := rawPost_finite x n
  obtain ⟨R,pos,sub⟩ := (k.isCompact.isBounded.union
    (boxes.isBounded.union pools)).subset_ball_lt 0 (0 : ℂ)
  have post : rawPost x n ⊆ ball 0 R := subset_union_left.trans sub
  obtain ⟨H,proj⟩ := punctured_projection pos k post
  refine ⟨R,H,pos,post,proj,?_,?_⟩
  · intro l z hz
    exact sub (.inr (.inl (mem_iUnion.mpr ⟨l,mem_image_of_mem _ hz⟩)))
  intro i z hz
  exact sub (.inr (.inr (mem_iUnion.mpr ⟨i,hz⟩)))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
