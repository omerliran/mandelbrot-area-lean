module

public import MandelbrotArea.DiskCapBasic

/-!
# A radial cap avoids the marked set after its initial time
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a z : ℂ} {M : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {t : I}

public theorem DiskFrames.cap_miss (f : DiskFrames M D χ) (u : a ∈ M) (v : z ∈ D a)
    (e : z ≠ a) (w : t ≠ 0) : f.cap a z t ∉ M := by
  rw [f.cap_eq u v]
  change χ a (closedCoord (χ a) z t) ∉ M
  intro hit
  have d := f.chart a u
  have coord := d.coord_mem v t
  have mark : χ a (closedCoord (χ a) z t) ∈ D a ∩ M := ⟨d.bij.mapsTo coord, hit⟩
  rw [f.layer.isolated u, mem_singleton_iff] at mark
  have zero := d.inj coord (mem_closedBall_self one_pos.le) (mark.trans (f.center a u).symm)
  have tip : invFunOn (χ a) (closedBall 0 1) z ≠ 0 := by
    intro eq
    exact e ((invFunOn_pos (d.bij.surjOn v)).2.symm.trans
      ((congrArg (χ a) eq).trans (f.center a u)))
  have time : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h => w (Subtype.ext h))
  exact mul_ne_zero time tip zero

end MandelbrotArea.Periods.Renorm.Coverage.Surface
