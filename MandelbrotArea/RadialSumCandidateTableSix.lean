module

public import MandelbrotArea.RadialSumCandidateTableRoot
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Six disjoint polynomial enclosures of the multiplier preimages
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four.Table

open MandelbrotArea.Periods.RadialSum.Candidate.Grid
open Ops

variable {α : Type} [Ops α] {E : α → ℂ} {xs ys : List α} {p q : G}

@[expose] public def chart0 : Tube :=
  ⟨[⟨28227139077,53006061758⟩,
    ⟨-3319686148,-2879264294⟩,
    ⟨82171410,-133634537⟩,
    ⟨11034334,5727806⟩,
    ⟨-523450,1179887⟩,
    ⟨-143180,-52876⟩,
    ⟨5519,-18657⟩],
    ⟨28106464437,53106301278⟩,20218,4409600000⟩

@[expose] public def chart1 : Tube :=
  ⟨[⟨-15652016683,103224710892⟩,
    ⟨345889763,-245474034⟩,
    ⟨-152469431,130179545⟩,
    ⟨-14382884,-3785689⟩,
    ⟨385829,-994102⟩,
    ⟨140473,67377⟩,
    ⟨-5236,19643⟩],
    ⟨-15825228200,103325663414⟩,12940,608422000⟩

@[expose] public def chart2 : Tube :=
  ⟨[⟨-131070264134,0⟩,
    ⟨5898011382,0⟩,
    ⟨165047844,0⟩,
    ⟨6930456,0⟩,
    ⟨269897,0⟩,
    ⟨5233,0⟩,
    ⟨-566,0⟩],
    ⟨-130905216290,0⟩,293,5905223000⟩

@[expose] public def chart3 : Tube :=
  ⟨[⟨-194079980653,0⟩,
    ⟨49581388,0⟩,
    ⟨-24451804,0⟩,
    ⟨-233355,0⟩,
    ⟨5345,0⟩,
    ⟨182,0⟩,
    ⟨0,0⟩],
    ⟨-194104432457,0⟩,6,69971000⟩

@[expose] public def chart4 : Tube :=
  ⟨[⟨28227139077,-53006061758⟩,
    ⟨-3319686148,2879264294⟩,
    ⟨82171410,133634537⟩,
    ⟨11034334,-5727806⟩,
    ⟨-523450,-1179887⟩,
    ⟨-143180,52876⟩,
    ⟨5519,18657⟩],
    ⟨28106464437,-53106301278⟩,20218,4409600000⟩

@[expose] public def chart5 : Tube :=
  ⟨[⟨-15652016683,-103224710892⟩,
    ⟨345889763,245474034⟩,
    ⟨-152469431,-130179545⟩,
    ⟨-14382884,3785689⟩,
    ⟨385829,994102⟩,
    ⟨140473,-67377⟩,
    ⟨-5236,-19643⟩],
    ⟨-15825228200,-103325663414⟩,12940,608422000⟩

@[expose] public def scaleD : ℕ := 10^11

@[expose] public def entry : Fin 6 → Tube :=
  ![chart0,chart1,chart2,chart3,chart4,chart5]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 14000000 in
public theorem checks : ∀ i : Fin 6, (entry i).check scaleD = true := by
  decide +kernel

set_option maxRecDepth 15000 in
public theorem apart : ∀ i j : Fin 6, i ≠ j →
    ((entry i).bound+(entry j).bound)^2 <
      ((entry i).center.add (neg (entry j).center)).sq := by
  decide +kernel

end Candidate.Four.Table

end
end MandelbrotArea.Periods.RadialSum
