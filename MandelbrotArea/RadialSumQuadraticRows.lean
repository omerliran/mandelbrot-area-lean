module

public import MandelbrotArea.RadialSumQuadraticSquares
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The full matrix of the transfer over all nontrivial angles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

@[expose] public def firstRow (u : Pair) : ℝ :=
  mass 4*‖u.1‖^2 + 2*(cosine 4+cosine 6)*mixed u +
    (mass 4+2*mass 6+mass 8)*‖u.2‖^2

@[expose] public def crossRow (u : Pair) : ℝ :=
  -(cosine 6*mixed u) - (mass 6+mass 8)*‖u.2‖^2

public theorem first_row (u : Pair) :
    HasSum (fun w ↦ ‖(shift w u).1‖^2) (firstRow u) := by
  let a := u.2*conj u.1
  have H := discount_sum (by decide : 3 ≤ 4)
  have G := discount_sum (by decide : 3 ≤ 6)
  have I := discount_sum (by decide : 3 ≤ 8)
  have F := (angle_sum (by decide : 3 ≤ 4) a).add (angle_sum (by decide : 3 ≤ 6) a)
  have y := ((H.mul_right (‖u.1‖^2)).add (F.mul_left 2)).add
    (((H.add (G.mul_left 2)).add I).mul_right (‖u.2‖^2))
  rw [firstRow,mixed,show u.2*conj u.1 = a from rfl,mul_assoc 2 (_+_),add_mul]
  refine y.congr_fun fun w ↦ ?_
  rw [shifted_first]
  dsimp only [a]
  ring

public theorem cross_row (u : Pair) :
    HasSum (fun w ↦ mixed (shift w u)) (crossRow u) := by
  have G := discount_sum (by decide : 3 ≤ 6)
  have I := discount_sum (by decide : 3 ≤ 8)
  have F := angle_sum (by decide : 3 ≤ 6) (u.2*conj u.1)
  refine (F.neg.sub ((G.add I).mul_right (‖u.2‖^2))).congr_fun ?_
  exact fun w ↦ shifted_mixed w u

public theorem last_row (u : Pair) :
    HasSum (fun w ↦ ‖(shift w u).2‖^2) (mass 8*‖u.2‖^2) := by
  exact ((discount_sum (by decide : 3 ≤ 8)).mul_right (‖u.2‖^2)).congr_fun
    (fun w ↦ shifted_last w u)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
