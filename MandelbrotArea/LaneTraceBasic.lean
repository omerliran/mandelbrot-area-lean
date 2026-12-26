module

public import MandelbrotArea.LaneSquareMain
public import MandelbrotArea.CapClockSeams
public import MandelbrotArea.CapJoinTimes
public import MandelbrotArea.TipCutTimes
public import MandelbrotArea.CapJoinEdges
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
# Time classification including the two cap joins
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
  {P : Gates S} {w : I}

/-- Time of a point of the outward radius in the full path.
The second cap is traversed backwards. -/
@[expose] public def gateTime (a : Bool) (q : I) : I :=
  if a then rightCut q else leftCut q

public theorem Gates.at_cap (P : Gates S) (l : Lane S) (a : Bool) (u t : I) :
    P.path l u (gateTime a t) = (P.point l a).cap u t := by
  cases a
  · exact (P.join l u).left_time t
  · exact (P.join l u).right_time t

public theorem Gates.at_core (P : Gates S) (l : Lane S) (u t : I) :
    P.path l u (tipTime 1 t) = l.core u t :=
  (P.join l u).tipTime t

public theorem gate_times (q : t ∈ Ioo (0 : I) 1) :
    (∃ r ∈ Ioo (0 : I) 1, t = tipTime 1 r) ∨
    ∃ a r, 0 < r ∧ t = gateTime a r := by
  rcases cap_times t with ⟨r,e⟩|⟨r,e⟩|⟨r,e⟩
  · refine Or.inr ⟨false,r,lt_of_le_of_ne r.property.1 ?_,e⟩
    rintro rfl
    apply q.1.ne
    rw [e]
    exact Subtype.ext (show (0:ℝ) = 0/4 by norm_num)
  · rcases eq_or_lt_of_le (show (0 : I) ≤ r from r.property.1) with f|f
    · subst r
      exact Or.inr ⟨false,1,zero_lt_one,e.trans (tipTime_zero 1)⟩
    rcases eq_or_lt_of_le (show r ≤ (1 : I) from r.property.2) with g|g
    · subst r
      exact Or.inr ⟨true,1,zero_lt_one,e.trans (tipTime_one 1)⟩
    exact Or.inl ⟨r,⟨f,g⟩,e⟩
  · refine Or.inr ⟨true,r,lt_of_le_of_ne r.property.1 ?_,e⟩
    rintro rfl
    apply q.2.ne
    rw [e]
    exact Subtype.ext (show (1:ℝ) - 0/2 = 1 by norm_num)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
