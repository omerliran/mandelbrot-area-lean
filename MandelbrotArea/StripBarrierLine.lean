module

public import MandelbrotArea.StripBarrierBasic

/-!
# The inverse image of a closed level segment stays below the upper edge
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ} {p q a b : ℝ}

public theorem StripWindow.segment (d : StripWindow f p q a b) :
    ∃ t < (1:ℝ), ∀ z ∈ band 1, (f z).im = b → (f z).re ∈ Icc 0 |q| → z.im ≤ t := by
  let T := hline b '' Icc (0:ℝ) |q|
  have k : IsCompact T := isCompact_Icc.image (hline_cont b)
  have n : T.Nonempty := (nonempty_Icc.mpr (abs_nonneg q)).image _
  have sub : T ⊆ f '' band 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact d.fill (by simp [d.span.le])
  have inv : AnalyticOnNhd ℂ (invFunOn f (band 1)) (f '' band 1) := by
    rintro _ ⟨z,m,rfl⟩
    exact inverse_analytic (band_open 1) d.inj m (d.reg z m)
  obtain ⟨w,j,maximal⟩ := k.exists_isMaxOn n
    (Complex.continuous_im.comp_continuousOn (inv.continuousOn.mono sub))
  refine ⟨_,(invFunOn_pos (sub j)).1.2,?_⟩
  intro z m e r
  have v : f z ∈ T := ⟨_,r,Complex.ext (hline_re _ _) ((hline_im _ _).trans e.symm)⟩
  simpa only [mem_ofPred_eq,comp_apply,d.inj.leftInvOn_invFunOn m] using maximal v

end MandelbrotArea.Periods.Renorm.Coverage.Surface
