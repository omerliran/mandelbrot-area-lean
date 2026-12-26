module

public import MandelbrotArea.LaneTraceMain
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
# A framed diagram for every finite layout of disjoint islands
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

/-- The same central path witnesses both directed classes. -/
public theorem Gates.depicts (P : Gates S) (u : I) :
    Depicts S.marks (P.sweep.trace u) (S.carried univ) := by
  rintro γ ⟨⟨l,b⟩,_,h⟩
  have y := (Lane.located (l,b)).ends.mpr h
  cases b
  · exact ⟨P.path l u, y.unique (P.class_of l u) P.apart, P.on_trace l u⟩
  · exact ⟨backPath (P.path l u), y.unique (P.class_of l u).reverse P.apart,
      fun t => P.on_trace l u (unitInterval.symm t)⟩

/-- The compact diagram required for the crossing argument exists
for every finite layout with pairwise disjoint closed islands. -/
public theorem Layout.base_diagram [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    ∃ (K : Set ℂ) (a : ℝ), S.marks ⊆ K ∧ (a : ℂ) ∉ K ∧
      Framed (invertAt a '' S.marks) (invertAt a '' K) ∧
      Depicts S.marks K (S.carried univ) := by
  let P := Layout.gates d
  obtain ⟨u,h,k⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  obtain ⟨a,n,f⟩ := P.framed (u := u) ⟨h,k⟩
  exact ⟨_,a,subset_union_left,n,f,P.depicts u⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
