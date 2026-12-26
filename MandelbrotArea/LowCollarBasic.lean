module

public import MandelbrotArea.StripMeanMain
public import MandelbrotArea.ClosedChartMain
public import MandelbrotArea.StripFluxBasic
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
# Closed disks and their lower strip neighborhoods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {K U V : Set ℂ} {i j : Idx} {x y z : ℂ}
  {f g : ℂ → ℂ} {r h t p q ε δ : ℝ}

/-- The closed physical disk bordered by the indicated end. -/
@[expose] public def Layout.island (S : Layout Idx) (i : Idx) :=
  S.chart i '' closedBall (0:ℂ) 1

/-- Fill the lower part of the strip with the physical disk. -/
@[expose] public def Layout.pool (S : Layout Idx) (i : Idx) (t : ℝ) :=
  S.island i ∪ S.strip i '' band t

/-- Every neighborhood of a compact set contains the image of a
sufficiently low band. -/
@[expose] public def Approaches (f : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∀ V : Set ℂ, IsOpen V → K ⊆ V → ∃ δ > 0, MapsTo f (band δ) V

public theorem Layout.closedChart (S : Layout Idx) (i : Idx) :
    ClosedChart (S.chart i) (S.island i) :=
  let p := S.collars.port i
  ⟨⟨_,p.large,p.analytic,p.inj⟩,rfl⟩

public theorem Layout.misses (S : Layout Idx) (i : Idx) : Disjoint (S.island i) S.region := by
  apply disjoint_left.mpr
  rintro _ ⟨z,v,rfl⟩
  exact (S.collars.port i).missing _ (mem_closedBall_zero_iff.mp v)

public theorem Layout.fibers (S : Layout Idx) (i : Idx)
    (a : x ∈ band (1/2)) (b : y ∈ band (1/2)) :
    S.strip i x = S.strip i y ↔ ∃ n : ℤ, x = y + (n:ℂ)*(S.width i:ℂ) :=
  S.collars.fibers S.cover S.domain (S.endLift i) (S.turn i) a b

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
