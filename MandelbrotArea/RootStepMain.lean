module

public import MandelbrotArea.RootStepLift
public import MandelbrotArea.RootStepSame
public import MandelbrotArea.RootStepUnique
public import MandelbrotArea.RootStepJoin
public import MandelbrotArea.RootStepParts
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
# Square-root transport across the two caps
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M K D U V : Set ℂ} {a b x y z w v p q : ℂ}
  {f g : ℂ → ℂ} {γ η ρ ξ τ : C(I,ℂ)} {s t : I}

/-- A continuous choice of a root on a set. -/
public structure BranchOn (a : ℂ) (K : Set ℂ) (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f K
  sq : ∀ z ∈ K, f z ^ 2 = z - a

public theorem BranchOn.mono (h : BranchOn a K f) (s : D ⊆ K) :
    BranchOn a D f :=
  ⟨h.cont.mono s,fun z t => h.sq z (s t)⟩

public theorem BranchOn.neg (h : BranchOn a K f) :
    BranchOn a K (fun z => -f z) :=
  ⟨h.cont.neg,fun z t => (neg_sq _).trans (h.sq z t)⟩

public theorem RootStep.capped (d : CapJoin M U V p q γ η ρ)
    (l : BranchOn a U f) (r : BranchOn a V g)
    (n : a ∉ U) (m : a ∉ V) :
    RootStep a η (f (η 0)) (g (η 1)) ↔ RootStep a d.path (f p) (g q) := by
  have u := rootStep_on l.cont l.sq d.first.inside
  have v := rootStep_on r.cont r.sq d.last.inside
  rw [d.first.start,d.start] at u
  rw [d.last.start,d.finish] at v
  refine ⟨fun h => RootStep.join d u h v,fun h => ?_⟩
  obtain ⟨x,y,b,c,e⟩ := RootStep.parts d h
  have i := b.unique u (fun t e => n (e ▸ d.first.inside t))
  have j := e.unique v (fun t s => m (s ▸ d.last.inside t))
  rwa [← i,← j]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
