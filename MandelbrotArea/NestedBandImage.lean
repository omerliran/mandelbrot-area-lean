module

public import MandelbrotArea.NestedBandBasic

/-!
# The exact image of a matched strip lift
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {B D : Layout Idx} {i : Idx} {a : ℝ} {f : ℂ → ℂ}

/-- Transport the inclusion lift through the two strip coordinates.
Every point of the target strip over the original exterior is attained. -/
public theorem LowMatch.bij [Fintype Idx] (d : LowMatch B D i a f) (h : NestedEnds B D) :
    BijOn f (band 1) (band 1 ∩ D.strip i ⁻¹' B.region) := by
  have u := (B.turn i).ordered.toEnds
  have v := (D.turn i).ordered.toEnds
  let F := unchannel (D.left i) (D.right i) ∘ f ∘ channel (B.left i) (B.right i)
  have lift : Raises D.proj B.proj disk F := by
    refine ⟨v.unchannel_reg.comp (d.analytic.comp u.channel_reg u.to_band)
      (d.into.comp u.to_band),v.to_disk.comp (d.into.comp u.to_band),?_⟩
    intro z hz
    have m := u.to_band hz
    exact (v.project D.cover (d.into m)).symm.trans ((d.over _ m).trans
      ((u.project B.cover m).trans (congrArg B.proj (u.inverse.1 hz))))
  have j : BijOn (unchannel (D.left i) (D.right i) ∘ f) (band 1)
      (disk ∩ D.proj ⁻¹' B.region) := by
    apply ((h.bij lift).comp u.reverse_chart).congr
    intro z hz
    simp only [F,comp_apply,u.inverse.2 hz]
  refine ⟨fun z hz => ⟨d.into hz,?_⟩,?_,?_⟩
  · change D.strip i (f z) ∈ B.region
    rw [d.over _ hz]
    exact B.strip_in i hz
  · intro x hx y hy e
    exact j.injOn hx hy (congrArg (unchannel (D.left i) (D.right i)) e)
  · rintro z ⟨m,n⟩
    have w : D.proj (unchannel (D.left i) (D.right i) z) ∈ B.region := by
      rw [← v.project D.cover m]
      exact n
    obtain ⟨x,hx,e⟩ := j.surjOn ⟨v.to_disk m,w⟩
    exact ⟨x,hx,v.reverse_chart.injOn (d.into hx) m e⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
