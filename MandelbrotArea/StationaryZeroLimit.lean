module

public import MandelbrotArea.StationaryExterior
public import MandelbrotArea.StationaryRemovable
public import MandelbrotArea.StationaryZeroPhase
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

/-!
# Removable limits have zero variation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
open Focus
namespace Configuration
variable {ι : Type} (L : Configuration ι)

/-- If the normalized double coefficient vanishes, the simple ones
vanish with it. Removable continuation works even for infinitely
many marks. Every compact set then has zero phase loss. -/
public theorem removable (zero : L.d = 0) : ∀ z, L.S z = 0 := by
  have t0 := L.td
  rw [zero] at t0
  have parts : ∀ a ∈ E L.A L.U, ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧
      ∀ᶠ z in 𝓝[≠] a, L.q z = f z := by
    intro a ma
    obtain ⟨f,af,e⟩ := principal_limit L.mu L.t t0 L.conv L.av ma
    refine ⟨f,af,?_⟩
    simpa only [Complex.ofReal_zero,zero_div,mul_zero,add_zero] using e
  obtain ⟨Q,aq,off,C,g⟩ := removable_growth L.an L.t parts
  have prod (z : ℂ) : L.T z = L.v z ^ 2 * Q z := by
    by_cases m : z ∈ E L.A L.U
    · rw [L.marked z m,zero,Complex.ofReal_zero,(v_marks L.conv L.av m).1]
      simp
    rw [off z m,(L.away z m).1]
  refine L.exterior (R₀ := 0) (Q := Q) (C := C) (fun z _ ↦ aq.analyticAt z)
    (fun z _ ↦ g z) off (fun z _ ↦ prod z) (le_refl 0) ?_
  intro K k _ nz
  exact zero_phase L.mu L.an L.t t0 L.conv L.av L.dir aq L.aS
    (fun z hz ↦ ⟨off z hz,(L.away z hz).2⟩) L.unit K k nz

end Configuration

end
end MandelbrotArea.Periods.Stationary
