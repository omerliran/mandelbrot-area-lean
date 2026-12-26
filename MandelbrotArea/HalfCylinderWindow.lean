module

public import MandelbrotArea.HalfCylinderBasic
import Mathlib.Algebra.Field.Periodic

/-!
# Representatives in a half-open strip window
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {x y z : ℂ} {p η : ℝ}

public theorem in_window (s₀ : 0 < p) (a : z ∈ band η) :
    ∃ n : ℤ, z + (n:ℂ)*(p:ℂ) ∈ window p η := by
  obtain ⟨n,i,_⟩ := existsUnique_add_zsmul_mem_Ico s₀ z.re 0
  refine ⟨n, ?_, ?_⟩
  · simpa [band] using a
  · simpa [zsmul_eq_mul] using i

public theorem window_unique (s₀ : 0 < p) (a : x ∈ window p η) (b₀ : y ∈ window p η)
    (n : ℤ) (h : x = y + (n:ℂ)*(p:ℂ)) : x = y := by
  have e : n = 0 := (existsUnique_add_zsmul_mem_Ico s₀ y.re 0).unique
    (by simpa [h,zsmul_eq_mul] using a.2)
    (by simpa using b₀.2)
  simpa [e] using h

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
