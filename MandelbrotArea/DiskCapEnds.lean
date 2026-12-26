module

public import MandelbrotArea.DiskCapBasic

/-!
# Endpoints and containment of the fixed radial caps
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a z : ℂ} {M : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}

public theorem DiskFrames.cap_start (f : DiskFrames M D χ) (u : a ∈ M) (v : z ∈ D a) :
    f.cap a z 0 = a := by
  rw [f.cap_eq u v]
  change χ a (closedCoord (χ a) z 0) = a
  simp [closedCoord, f.center a u]

public theorem DiskFrames.cap_tip (f : DiskFrames M D χ) (u : a ∈ M) (v : z ∈ D a) :
    f.cap a z 1 = z := by
  rw [f.cap_eq u v]
  change χ a (closedCoord (χ a) z 1) = z
  simpa [closedCoord] using (invFunOn_pos ((f.chart a u).bij.surjOn v)).2

public theorem DiskFrames.cap_inside (f : DiskFrames M D χ) (u : a ∈ M) (v : z ∈ D a)
    (t : I) : f.cap a z t ∈ D a := by
  rw [f.cap_eq u v]
  exact (f.chart a u).bij.mapsTo ((f.chart a u).coord_mem v t)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
