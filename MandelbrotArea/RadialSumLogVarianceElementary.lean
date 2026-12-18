module

public import MandelbrotArea.RadialSumLogVarianceBound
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
# Elementary logarithmic and geometric sums on odd rows
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Variance

@[expose] public def oddPart (F : ℕ → ℝ) (i : ℕ) :=
  if 2 ∣ i+1 then 0 else F i

@[expose] public def geo (x : ℝ) (i : ℕ) := x^(i+1)
@[expose] public def logTerm (x : ℝ) (i : ℕ) := x^(i+1)/(i+1:ℝ)
@[expose] public def logAll (x : ℝ) := -Real.log (1-x)
@[expose] public def logOdd (x : ℝ) := (Real.log (1+x)-Real.log (1-x))/2

public lemma log_sum (h : |x| < 1) : HasSum (logTerm x) (logAll x) :=
  Real.hasSum_pow_div_log_of_abs_lt_one h

public lemma even_indices (F : ℕ → ℝ) :
    HasSum (fun i ↦ F (2*i)) y ↔ HasSum (oddPart F) y := by
  have e : Injective (fun i : ℕ ↦ 2*i) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two h
  rw [← e.hasSum_iff (f:=oddPart F) (fun i h ↦ by
    rw [oddPart,ite_eq_left]
    by_contra d
    exact h ⟨i/2,by dsimp only; omega⟩)]
  have b : oddPart F ∘ (fun i ↦ 2*i) = fun i ↦ F (2*i) := by
    funext i
    rw [comp_apply,oddPart,ite_eq_right (by omega : ¬ 2 ∣ 2*i+1)]
  rw [b]

public lemma log_odd (h : |x| < 1) : HasSum (oddPart (logTerm x)) (logOdd x) := by
  apply (even_indices _).mp
  refine ((Real.hasSum_log_sub_log_of_abs_lt_one h).div_const 2).congr_fun fun i ↦ ?_
  rw [logTerm]
  push_cast
  ring

public lemma geo_sum (h : |x| < 1) : HasSum (geo x) (x/(1-x)) := by
  have a := (hasSum_geometric_of_norm_lt_one (show ‖x‖ < 1 by simpa using h)).mul_left x
  rw [← div_eq_mul_inv] at a
  exact a.congr_fun fun i ↦ pow_succ' _ _

public lemma geo_odd (h : |x| < 1) : HasSum (oddPart (geo x)) (x/(1-x^2)) := by
  apply (even_indices _).mp
  have a := (hasSum_geometric_of_norm_lt_one (ξ:=x^2) (by
    rw [norm_pow,Real.norm_eq_abs]; nlinarith [abs_nonneg x])).mul_left x
  rw [← div_eq_mul_inv] at a
  exact a.congr_fun fun i ↦ by rw [geo,pow_succ',pow_mul]

end Variance

end LogMean

end
end MandelbrotArea.Periods.RadialSum
