module

public import MandelbrotArea.RailJacobianBoxes
public import MandelbrotArea.RailJacobianArea
public import MandelbrotArea.RailJacobianPairs
public import MandelbrotArea.RailJacobianDet
public import MandelbrotArea.RailJacobianDerivative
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
# An area bound without counting intersections
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {U V W J K T : Set ℝ} {a b x y s r t : ℝ} {h : ℕ}
  {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {G P : ℂ → ℂ} {Y Z : Set ℂ}
  {U' W' K' : Set ℝ} {R : Set (ℝ × ℝ)}
  {F H : ℂ → ℂ} {z w : ℂ}
open scoped ENNReal
variable {D Z Y₀ : Set ℂ} {f : ℂ → ℂ}

/-- Record the two base labels at once. The transition is injective,
whereas the map recording the two labels may have multiple fibers. -/
public theorem crossPairs_area (p : volume K ≠ ⊤) (q : volume K' ≠ ⊤)
    (v : volume.real K ≤ 24) (u : volume.real K' ≤ 24)
    (m : MeasurableSet D) (a₀ : ∀ z ∈ D, DifferentiableAt ℂ f z)
    (e : D ⊆ rowBand K) (l : MapsTo f D (rowBand K')) (b₀ : InjOn f D)
    (c : ∀ z ∈ rowBand K, ∀ w ∈ rowBand K', F z = H w → z ∈ D ∧ f z = w) :
    volume (crossPairs F H K K') ≤ 48 := by
  refine (crossPairs_le c).trans (le_trans ?_ (box_area_le p q v u e l.image_subset))
  exact area_le_pair m (fun z t => (railCoordinates_deriv (a₀ z t)).1)
    (fun z t => (a₀ z t).restrictScalars ℝ) b₀
    (fun z t => rail_det_le (a₀ z t) (railCoordinates_deriv (a₀ z t)).2)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
