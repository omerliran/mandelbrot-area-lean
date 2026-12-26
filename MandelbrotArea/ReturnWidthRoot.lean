module

public import MandelbrotArea.ReturnWidthBasic

/-!
# Lifting a target strip through one quadratic step
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx Jdx : Type} {S : Layout Idx} {T : Layout Jdx} {c : ℂ}

public theorem rootStrip (j : Jdx) (m : MapsTo (quad c) S.regionᶜ T.regionᶜ)
    (w : c ∉ T.region) : ∃ g, RootStrip S T c j g := by
  have a : AnalyticOnNhd ℂ (fun z => T.strip j z - c) (band 1) :=
    fun z hz => (T.strip_reg j z hz).sub analyticAt_const
  have free : 0 ∉ (fun z => T.strip j z - c) '' band 1 := by
    rintro ⟨z, hz, e⟩
    exact w (sub_eq_zero.mp e ▸ T.strip_in j hz)
  obtain ⟨g, reg, sq⟩ := Extremal.root (band_open _) (band_simple zero_lt_one) a free
  have over (z : ℂ) : quad c (g z) = T.strip j z := by
    rw [quad, sq z, sub_add_cancel]
  refine ⟨g, reg, ?_, fun z _ => over z⟩
  intro z hz
  by_contra h
  have out := m (show g z ∈ S.regionᶜ from h)
  rw [over z] at out
  exact out (T.strip_in j hz)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
