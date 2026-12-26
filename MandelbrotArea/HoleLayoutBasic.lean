module

public import MandelbrotArea.EndAccessBox
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.Thickening
public import MandelbrotArea.DiskCoverExistence

/-!
# Ordinary input data of analytically parametrized holes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {U V W : Set ℂ} {P C f g : ℂ → ℂ}
  {R ε s t r : ℝ} {i j : Idx} {x y z : ℂ}

/-- Ordinary data for finitely many closed analytic disks. No covering,
exterior connectivity, strip or collar data enter the definition. -/
public structure Holes (Idx : Type) where
  chart : Idx → ℂ → ℂ
  radius : Idx → ℝ
  extra : ∀ i, 1 < radius i
  analytic : ∀ i, AnalyticOnNhd ℂ (chart i) (ball 0 (radius i))
  inj : ∀ i, InjOn (chart i) (ball 0 (radius i))
  apart : Pairwise fun i j =>
    Disjoint (chart i '' closedBall 0 1) (chart j '' closedBall 0 1)

namespace Holes

@[expose] public def hole (D : Holes Idx) (i : Idx) := D.chart i '' closedBall 0 1
@[expose] public def exterior (D : Holes Idx) := (⋃ i, D.hole i)ᶜ
@[expose] public def enlarged (D : Holes Idx) (i : Idx) (r : ℝ) := D.chart i '' ball 0 r

public structure Room (D : Holes Idx) (r : ℝ) : Prop where
  large : 1 < r
  small : ∀ i, r < D.radius i
  separate : Pairwise fun i j => Disjoint (D.enlarged i r) (D.enlarged j r)

public theorem compact (D : Holes Idx) (i : Idx) : IsCompact (D.hole i) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((D.analytic i).continuousOn.mono (closedBall_subset_ball (D.extra i)))

public theorem open_exterior [Fintype Idx] (D : Holes Idx) : IsOpen D.exterior :=
  (isClosed_iUnion_of_finite (fun i => (D.compact i).isClosed)).isOpen_compl

public theorem contained (D : Holes Idx) (i : Idx) (l : 1 < r) :
    D.hole i ⊆ D.enlarged i r := image_mono (closedBall_subset_ball l)

end Holes

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
