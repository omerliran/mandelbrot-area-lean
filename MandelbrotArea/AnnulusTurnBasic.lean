module

public import MandelbrotArea.LowCollarMain
public import MandelbrotArea.StripWindingBasic
public import MandelbrotArea.StripCollarFiber
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Transporting one turn along a free homotopy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U K : Set ℂ}
  {f g F P C : ℂ → ℂ} {h s t p r : ℝ} {x y z : ℂ}
  {γ β : I → ℂ} {H : I × I → ℂ}

/-- One positive turn through the strip of the chosen disk. -/
@[expose] public def Layout.OneTurn (S : Layout Idx) (i : Idx) (γ : I → ℂ) : Prop :=
  ∃ L : I → ℂ, Continuous L ∧ (∀ u, L u ∈ band 1) ∧
    (∀ u, S.strip i (L u) = γ u) ∧ L 1 = L 0 + S.width i

/-- A horizontal period of a strip, parametrized by the unit interval. -/
@[expose] public def lap (f : ℂ → ℂ) (s : ℝ) (u : I) := f (hline s u)

public theorem lap_cont (a : ContinuousOn f (band h)) (b : s ∈ Ioo 0 h) :
    Continuous (lap f s) :=
  a.comp_continuous (f := fun u : I => hline s u)
    ((hline_cont s).comp continuous_subtype_val) (fun u => hline_in b u)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
