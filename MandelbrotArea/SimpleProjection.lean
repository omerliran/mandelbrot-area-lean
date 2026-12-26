module

public import MandelbrotArea.SimpleCollapse
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Compact projection of a punctured piece
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
namespace Fan

variable {g χ M H : ℂ → ℂ} {S C U V : Set ℂ} {a z w l L : ℂ} {r k n N : ℕ}

/-- If all fibers can be pushed outward near the puncture without
changing the projection, a single compact shell has the entire image.
Maximize the radius separately on each truncated fiber. -/
public lemma compact_projection {P : ℂ → ℂ} (k : IsCompact S)
    (u : ContinuousOn χ S) (o : χ a = 0) (nz : ∀ z ∈ S \ {a}, χ z ≠ 0)
    (d : ContinuousOn P (S \ {a}))
    (push : ∀ᶠ z in 𝓝 a, z ∈ S \ {a} →
      ∃ w ∈ S, ‖χ z‖ < ‖χ w‖ ∧ P w = P z) :
    IsCompact (P '' (S \ {a})) := by
  obtain ⟨R,r,h⟩ := Metric.eventually_nhds_iff.mp push
  have sub : S \ ball a R ⊆ S \ {a} := sdiff_subset_sdiff Subset.rfl
    (singleton_subset_iff.mpr (mem_ball_self r))
  suffices e : P '' (S \ {a}) ⊆ P '' (S \ ball a R) by
    rw [Subset.antisymm e (image_mono sub)]
    exact (k.diff isOpen_ball).image_of_continuousOn (d.mono sub)
  rintro _ ⟨z,w,rfl⟩
  let T := S ∩ (fun x ↦ ‖χ x‖) ⁻¹' Ici ‖χ z‖
  have t : IsClosed T := u.norm.preimage_isClosed_of_isClosed k.isClosed isClosed_Ici
  have s : T ⊆ S \ {a} := by
    intro x b
    refine ⟨b.1,?_⟩
    rintro (e : x = a)
    have p : ‖χ z‖ ≤ ‖χ x‖ := b.2
    rw [e,o,norm_zero] at p
    exact (norm_pos_iff.mpr (nz z w)).not_ge p
  let V := T ∩ P ⁻¹' {P z}
  have v : V ⊆ S := inter_subset_left.trans (s.trans sdiff_subset)
  have i : IsCompact V := k.of_isClosed_subset
    ((d.mono s).preimage_isClosed_of_isClosed t isClosed_singleton) v
  obtain ⟨y,b,q⟩ := i.exists_isMaxOn ⟨z,⟨w.1,le_rfl⟩,rfl⟩ (u.norm.mono v)
  refine ⟨y,⟨v b,?_⟩,b.2⟩
  intro yb
  obtain ⟨x,c,l,j⟩ := h (mem_ball.mp yb) (s b.1)
  have xy : ‖χ z‖ ≤ ‖χ y‖ := b.1.2
  exact l.not_ge (q (show x ∈ V from ⟨⟨c,xy.trans l.le⟩,j.trans b.2⟩))

end Fan

end
end MandelbrotArea.Periods.Renorm.Coverage
