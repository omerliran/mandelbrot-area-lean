module

public import MandelbrotArea.ClosedChartRoom
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind
public import Ray.Analytic.Log
public import Ray.Analytic.Analytic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MandelbrotArea.SquaringChart
public import MandelbrotArea.DiskLift

/-!
# Changing disk coordinates with room up to the boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {U V W K E : Set ℂ} {P C f g ψ φ : ℂ → ℂ}
  {R ε s t r : ℝ} {i j : Idx} {x y z : ℂ}

/-- Express the chart inside an arbitrary open disk coordinate.
All identities hold on the whole closed disk. -/
public theorem ClosedChart.factor (a : ClosedChart f K) (b : DiskMap g V) (m : K ⊆ V) :
    ∃ φ, ClosedChart φ (disk ∩ g ⁻¹' K) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, g (φ z) = f z := by
  have o : IsOpen V := b.bij.image_eq ▸ b.openImage _ isOpen_ball Subset.rfl
  have i := b.bij.invOn_invFunOn
  have r : AnalyticOnNhd ℂ (invFunOn g disk) V := by
    intro y hy
    obtain ⟨z,h,rfl⟩ := b.bij.surjOn hy
    exact inverse_analytic isOpen_ball b.bij.injOn h (b.analytic z h)
  have e : invFunOn g disk '' K = disk ∩ g ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨b.bij.surjOn.mapsTo_invFunOn (m h),show g (invFunOn g disk y) ∈ K by rw [i.2 (m h)]; exact h⟩
    · exact fun h => ⟨g z,h.2,i.1 h.1⟩
  refine ⟨invFunOn g disk ∘ f,?_,fun z h => i.2 (m (a.bij.mapsTo h))⟩
  rw [← e]
  exact a.compose o m r i.2.injOn

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
