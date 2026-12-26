module

public import MandelbrotArea.BaseBufferMain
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
# Choosing four rails by the area of intersecting pairs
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

/-- Open-time strip of a set of real bases. -/
@[expose] public def rowBand (K : Set ℝ) := {z : ℂ | z ∈ band 1 ∧ z.re ∈ K}

/-- Image of one open-time vertical. -/
@[expose] public def openRail (F : ℂ → ℂ) (s : ℝ) :=
  (fun t => F (xy (s,t))) '' Ioo (0:ℝ) 1

/-- All pairs of bases with an interior intersection. -/
@[expose] public def crossPairs (F H : ℂ → ℂ) (K K' : Set ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K' ∧ ¬Disjoint (openRail F p.1) (openRail H p.2)}

public theorem rowBand_volume (K : Set ℝ) :
    volume (rowBand K) = volume K := strip_volume K

public theorem rowBand_open (o : IsOpen K) : IsOpen (rowBand K) :=
  (isOpen_Ioo.preimage Complex.continuous_im).inter (o.preimage Complex.continuous_re)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
