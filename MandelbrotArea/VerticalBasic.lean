module

public import MandelbrotArea.PairGeometryMain
public import MandelbrotArea.EndAccessBox
public import MandelbrotArea.RimLiftAlign
public import MandelbrotArea.RimWitnessMain
public import MandelbrotArea.LeafMassMain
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
# The closed verticals in a buffered passage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {X Y : Side S}
  {i k : Idx} {a b z : ℂ} {s r : ℝ} {t : I} {γ η ρ ξ : C(I,ℂ)} {v : I → ℂ}
  {m n j h : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}

/-- Use the closed horizontal interval, including the two outer
verticals. Its open part is the interval for transverse measure. -/
@[expose] public def Passage.baseInterval (E : Passage S) :=
  Icc (E.lo+1) (E.hi-1)

public theorem Passage.leaf_box (u : s ∈ E.baseInterval) (q : r ∈ Icc (0:ℝ) 1) :
    xy (s,r) ∈ E.box :=
  ⟨by rwa [fullBand,mem_ofPred,xy_im],by rwa [xy_re]⟩

public theorem Passage.leaf_cont (u : s ∈ E.baseInterval) :
    ContinuousOn (E.leaf s) (Icc 0 1) := by
  have c : Continuous (fun t : ℝ => xy (s,t)) := by rw [xy_eq]; fun_prop
  exact E.box_cont.comp c.continuousOn (fun _ h => leaf_box u h)

@[expose] public def Passage.vertical (E : Passage S) (s : ℝ) (u : s ∈ E.baseInterval) :
    C(I,ℂ) :=
  ⟨fun t => E.leaf s t,
    (leaf_cont u).comp_continuous continuous_subtype_val (fun t => t.property)⟩

@[expose] public def Passage.verticalLift (E : Passage S) (s : ℝ) : I → ℂ :=
  fun t => E.start.lift (xy (s,t))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
