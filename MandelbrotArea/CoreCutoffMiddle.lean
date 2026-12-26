module

public import MandelbrotArea.CoreCutoffBasic
import Mathlib.Tactic.NormNum

/-!
# Compactness of the projected middle curves
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type}

public theorem Layout.middle_compact [Finite Idx] (S : Layout Idx) : IsCompact S.middle := by
  apply isCompact_iUnion
  intro i
  let f := S.strip i ∘ hline (1/2)
  have m (t : ℝ) : hline (1/2) t ∈ band 1 :=
    hline_in (by constructor <;> norm_num) t
  have c : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (S.strip_reg i _ (m t)).continuousAt.comp (hline_cont _).continuousAt
  have e : range f = f '' Icc 0 (S.width i) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨n,x,j,h⟩ := reduce_point (S.width_pos i) (hline (1/2) t)
    rw [hline_im] at h
    change _ = hline (1/2) x at h
    refine ⟨x,j,?_⟩
    simp only [f,comp_apply,← h]
    exact (S.turn i).project_int S.cover (m t) n
  change IsCompact (range f)
  rw [e]
  exact isCompact_Icc.image c

end MandelbrotArea.Periods.Renorm.Coverage.Surface
