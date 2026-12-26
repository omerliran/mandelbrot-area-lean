module

public import MandelbrotArea.DiskCapBasic

/-!
# Interior of a radial cap before its tip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a z : ℂ} {C : ℂ → ℂ} {K M : Set ℂ} {D : ℂ → Set ℂ}
  {t : I} {χ : ℂ → ℂ → ℂ}

public theorem ClosedChart.coord_in (d : ClosedChart C K) (v : z ∈ K) (h : t < 1) :
    closedCoord C z t ∈ disk := by
  have b := mem_closedBall_zero_iff.mp (invFunOn_pos (d.bij.surjOn v)).1
  rw [disk, mem_ball_zero_iff, closedCoord, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg t.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right t.property.1 b) h

public theorem DiskFrames.cap_in (f : DiskFrames M D χ) (u : a ∈ M) (v : z ∈ D a)
    (h : t < 1) : f.cap a z t ∈ interior (D a) := by
  rw [f.cap_eq u v, ← (f.chart a u).inside]
  exact mem_image_of_mem (χ a) ((f.chart a u).coord_in v h)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
