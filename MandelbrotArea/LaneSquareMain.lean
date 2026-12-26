module

public import MandelbrotArea.LaneSquareGate
public import MandelbrotArea.LaneSquareRegion
public import MandelbrotArea.LaneSquareCollision
public import MandelbrotArea.CapJoinTravel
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
# Simultaneous capped paths from the physical boxes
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

/-- A simultaneous choice of portal charts over all unoriented lanes. -/
public structure Gates (S : Layout Idx) where
  apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j))
  point : ∀ (l : Lane S) (a : Bool), Gate l a

@[expose] public def Layout.gates (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    Gates S := ⟨d,fun l a => Classical.choice (gate_exists l a)⟩

variable (P : Gates S)

public theorem Gates.join (l : Lane S) (u : I) :
    CapJoin S.marks (S.island (P.point l false).label) (S.island (P.point l true).label)
      (S.chart (P.point l false).label 0) (S.chart (P.point l true).label 0)
      ((P.point l false).cap u) (l.core u) ((P.point l true).cap u) := by
  refine ⟨(P.point l false).cap_ok u P.apart, (P.point l true).cap_ok u P.apart,
    ?_,?_,fun t => core_miss l u t P.apart⟩
  · change S.chart _ (((1 : I).val : ℂ) * (P.point l false).dir u) = _
    rw [show (1 : I).val = (1 : ℝ) from rfl,Complex.ofReal_one,one_mul]
    exact (P.point l false).tip u
  · change S.chart _ (((1 : I).val : ℂ) * (P.point l true).dir u) = _
    rw [show (1 : I).val = (1 : ℝ) from rfl,Complex.ofReal_one,one_mul]
    exact (P.point l true).tip u

@[expose] public def Gates.path (l : Lane S) (u : I) : C(I,ℂ) := (P.join l u).path

public theorem Gates.cont (l : Lane S) :
    Continuous (fun p : I × I => P.path l p.1 p.2) :=
  CapJoin.travel (P.join l) (P.point l false).cap_cont l.core_cont
    (P.point l true).cap_cont

public theorem Gates.class_of (l : Lane S) (u : I) :
    ByEnds l.rep.start l.rep.finish (P.path l u) :=
  Passage.vertical_class (l.along_mem u) (P.join l u)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
