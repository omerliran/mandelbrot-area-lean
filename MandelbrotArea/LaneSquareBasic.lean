module

public import MandelbrotArea.SweepRadialMain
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
# Parametrizing the full square of a long passage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {l k : Lane S} {u t r v : I}
  {i j : Idx} {x y z : ℂ} {C : ℂ → ℂ} {K : Set ℂ} {a b : Bool}

/-- Traverse the entire closed base interval of a long passage. -/
@[expose] public def Lane.along (l : Lane S) (u : I) : ℝ :=
  (l.rep.lo + 1) + ((l.rep.hi - 1) - (l.rep.lo + 1)) * u.val

public theorem Lane.depth (l : Lane S) :
    0 < (l.rep.hi - 1) - (l.rep.lo + 1) := by
  have h := l.long
  rw [Passage.span_log] at h
  linarith

public theorem Lane.along_mem (l : Lane S) (u : I) : l.along u ∈ l.rep.baseInterval := by
  unfold along
  exact ⟨le_add_of_nonneg_right (mul_nonneg l.depth.le u.property.1),
    by linarith [mul_le_of_le_one_right l.depth.le u.property.2]⟩

public theorem Lane.along_inj (l : Lane S) : Injective l.along := by
  intro u v h
  exact Subtype.ext (mul_left_cancel₀ l.depth.ne' (add_left_cancel h))

@[expose] public def Lane.core (l : Lane S) (u : I) : C(I,ℂ) :=
  l.rep.vertical (l.along u) (l.along_mem u)

public theorem Lane.core_cont (l : Lane S) :
    Continuous (fun p : I × I => l.core p.1 p.2) := by
  have c : Continuous (fun p : I × I => xy (l.along p.1,p.2.val)) := by
    rw [xy_eq]
    unfold along
    fun_prop
  exact l.rep.box_cont.comp_continuous c fun p =>
    Passage.leaf_box (l.along_mem p.1) p.2.property

/-- The first and second rims, in the chosen orientation of a lane. -/
@[expose] public def rimTime (a : Bool) : I := if a then 1 else 0

/-- A continuously varying direction in one fixed mark chart. -/
public structure Gate (l : Lane S) (a : Bool) where
  label : Idx
  dir : I → ℂ
  cont : Continuous dir
  unit : ∀ u, ‖dir u‖ = 1
  tip : ∀ u, S.chart label (dir u) = l.core u (rimTime a)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
