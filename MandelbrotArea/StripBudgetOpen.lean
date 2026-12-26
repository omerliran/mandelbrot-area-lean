module

public import MandelbrotArea.StripBudgetBasic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Open images of strict superlevel sets of the inverse Jacobian
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {H : ℂ → ℂ} {A : Set ℂ}

public theorem StripMap.open_level (h : StripMap H) (o : IsOpen A)
    (s : A ⊆ band 1) (t : ℝ) :
    IsOpen (H '' (A ∩ {z | t < stripWeight H z})) := by
  have j : ContinuousOn (stripJac H) A :=
    ((h.reg.deriv.continuousOn.norm.pow 2).mono s).congr
      (fun _ p => stripJac_in H (s p))
  have w : ContinuousOn (stripWeight H) A :=
    j.inv₀ (fun _ p => (h.positive (s p)).ne')
  have u : IsOpen (A ∩ {z | t < stripWeight H z}) :=
    w.isOpen_inter_preimage o isOpen_Ioi
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,m,rfl⟩
  have p := s m.1
  rw [← (h.reg _ p).hasStrictDerivAt.map_nhds_eq (h.ne _ p)]
  exact image_mem_map (u.mem_nhds m)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
