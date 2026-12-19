module

public import MandelbrotArea.RadialSumWeightedZeroBrackets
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
# Consequences for both proposed unweighted sums
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Zeros

/-- Both roots stay in these open intervals under the tighter area ceiling. -/
public theorem concentrated (v : volume.real attracting ≤ 1.5065918956) :
    ∃ x ∈ Ioo (-0.659992 : ℝ) (-0.413843), ∃ y ∈ Ioo (0.333266 : ℝ) 0.477553, Pair x y :=
  pair_of_signs (v.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (at0 v) (at1 v) at2 (at3 v)

public theorem proposed
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) ∈
      ({Candidate.radial,Candidate.Parity.oddRadial} : Set ℂ)) :
    ∃ x ∈ Ioo (-0.659992 : ℝ) (-0.413843), ∃ y ∈ Ioo (0.333266 : ℝ) 0.477553, Pair x y :=
  concentrated (trial_window h).2

public theorem exclude
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) ∈
      ({Candidate.radial,Candidate.Parity.oddRadial} : Set ℂ))
    {D : ℝ → ℝ} (d : AnalyticOnNhd ℝ D (Ioo (-1 : ℝ) 1)) (e : D 0 ≠ 0)
    {u : ℝ} (a : 0 < u) (b : u ≤ 1) :
    ¬ ∀ t ∈ Ioo (0 : ℝ) u, D t*change t = α+t*β :=
  no_local_fraction ((trial_window h).2.trans (by norm_num)) d e a b

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
