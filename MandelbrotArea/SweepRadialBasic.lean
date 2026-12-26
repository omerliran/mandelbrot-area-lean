module

public import MandelbrotArea.SweepFrameInvert
public import MandelbrotArea.ClosedChartRoom
public import MandelbrotArea.ClosedChartInner
public import MandelbrotArea.TargetChart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Radial traces in mark charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Λ Idx : Type} {M K D : Set ℂ} {W : Sweep Λ M} {b u t : I} {z y e : ℂ}
  {a r : ℝ} {S : Layout Idx} {J C : ℂ → ℂ}

/-- Inside a mark chart, every noncentral path point lies on a full radius
of the diagram. There may be arbitrarily many such radii, or none. -/
@[expose] public def Spokes (C : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∀ y ∈ disk, y ≠ 0 → C y ∈ K →
    ∃ e : ℂ, ‖e‖ = 1 ∧ (∃ u : I, y = (u.val : ℂ) * e) ∧
      ∀ t : I, C ((t.val : ℂ) * e) ∈ K

public theorem Spokes.push (s : Spokes C K) (i : Injective J) :
    Spokes (J ∘ C) (J '' K) := by
  intro y hy n p
  obtain ⟨z,hz,q⟩ := p
  have f : z = C y := i q
  obtain ⟨e,d,v,c⟩ := s y hy n (f ▸ hz)
  exact ⟨e,d,v,fun t => mem_image_of_mem _ (c t)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
