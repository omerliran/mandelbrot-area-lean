module

public import MandelbrotArea.OmitBandBasic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Preservation of the strip weight under real translations
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {G H : ℂ → ℂ} {z : ℂ}

public theorem stripWeight_shift {w : ℝ} (p : z ∈ band 1) (b : StripMap G)
    (e : ∀ y ∈ band 1, G (y + w) = H y) :
    stripWeight H z = stripWeight G (z + w) := by
  have q : z + w ∈ band 1 := by simpa [band] using p
  have d := HasDerivAt.comp_add_const z (w : ℂ) (b.reg _ q).differentiableAt.hasDerivAt
  have u : (fun y : ℂ => G (y + w)) =ᶠ[𝓝 z] H :=
    ((band_open 1).eventually_mem p).mono e
  unfold stripWeight
  rw [stripJac_in _ p, stripJac_in _ q, ← u.deriv_eq, d.deriv]

public theorem stripWeight_eqOn (p : z ∈ band 1) (e : EqOn G H (band 1)) :
    stripWeight G z = stripWeight H z := by
  have u : G =ᶠ[𝓝 z] H := ((band_open 1).eventually_mem p).mono fun _ m => e m
  unfold stripWeight
  rw [stripJac_in _ p, stripJac_in _ p, u.deriv_eq]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
