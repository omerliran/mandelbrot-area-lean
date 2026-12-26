module

public import MandelbrotArea.RailJacobianMain
public import MandelbrotArea.SourceSymmetry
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
# Analytic comparison of recovered lane charts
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
  {n : ℕ} {x₀ : ℂ} {i : Idx} {E' : Passage A}
  {G' F' : ℂ → ℂ} {Z₀ Y₁ : Set ℂ} {j : Idx}
  {u v c d : ℝ}

/-- An actual injective holomorphic chart on a union of vertical
strips. No connectedness of its base is required. -/
public structure RailChart (K : Set ℝ) (F : ℂ → ℂ) : Prop where
  good : IsOpen K
  reg : AnalyticOnNhd ℂ F (rowBand K)
  inj : InjOn F (rowBand K)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
