module

public import MandelbrotArea.OpenCollarLift
public import MandelbrotArea.OpenCollarPaths
public import MandelbrotArea.OpenCollarNested
public import MandelbrotArea.OpenCollarDisjoint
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
# Constancy of the lifted end over a connected motion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx}
  {X Y : Side S} {α : Idx → ℝ} {ε r s t : ℝ} {f g F : ℂ → ℂ}
  {x y z : ℂ} {K L : Set ℂ}

public theorem Side.low_unique (u : r ≤ 1/2) (a : z ∈ X.lowBand r)
    (b : z ∈ Y.lowBand r) : X = Y := by
  apply Side.arc_ext
  by_contra m
  linarith only [X.height_sum Y m a.1,a.2,b.2,u]

/-- During a connected motion over the exterior part of a filled
strip, the lift cannot leave its initial low band. This also holds
at the limiting height one half. -/
public theorem Side.stays {Z : Type*} [TopologicalSpace Z] {U : Set Z} {γ : Z → ℂ}
    {x : Z} (X : Side S) (u : r ≤ 1/2) (o : IsPreconnected U)
    (c : ContinuousOn γ U) (m : MapsTo γ U disk)
    (k : MapsTo (S.proj ∘ γ) U (S.pool i r)) (l : x ∈ U)
    (b : γ x ∈ X.lowBand r) : MapsTo γ U (X.lowBand r) := by
  intro y hy
  refine ⟨m hy,?_⟩
  by_contra! p
  have v : ContinuousOn X.place disk := X.orient.channel_reg.continuousOn
  obtain ⟨z,j,e⟩ := o.intermediate_value l hy
    (Complex.continuous_im.comp_continuousOn (v.comp c m))
    (show r ∈ Icc (X.place (γ x)).im (X.place (γ y)).im from ⟨b.2.le,p⟩)
  change (X.place (γ z)).im = r at e
  obtain ⟨Y,_,a⟩ := S.pool_lift i u (m j) (k j)
  by_cases s : X.arc = Y.arc
  · rw [Side.arc_ext s] at e
    exact a.2.ne e
  linarith only [X.height_sum Y s (m j),e,a.2,u]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
