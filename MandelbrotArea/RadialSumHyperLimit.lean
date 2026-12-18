module

public import MandelbrotArea.RadialSumHyperFar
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
# A balanced hypergeometric approximation with vanishing absolute error on a fixed disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Hyper

open Susceptibility Rotation Forward Transfer Deform Band
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public lemma admissible (t : Ready q) (l : ‖b‖ ≤ 1/1024) : ‖b‖ * Disk.rate q < 1 :=
  (mul_le_mul l t.2.2.1 (Disk.rate_pos t.1.pos).le (by norm_num)).trans_lt (by norm_num)

public lemma actual_sum (t : Ready q) (l : ‖b‖ ≤ 1/1024) :
    HasSum (fun r ↦ actual q r * b^r) (Inner.core q b) := by
  have h := ((Disk.shifted_sum t.1 (admissible t l)).mul_left
    ((π:ℂ)/60 * (q:ℂ)^3)).div_const (Forward.choose q:ℂ)
  refine h.congr_fun fun _ ↦ ?_
  rw [actual]
  ring

public theorem identity (t : Ready q) (l : ‖b‖ ≤ 1/1024) :
    Inner.core q b - (Rotation.weight q:ℂ) * model q b =
      ∑' r, gap q r * b^r := by
  have y := (Summable.of_norm_bounded allowance_sum (dominated t l)).hasSum
  have u := ((actual_sum t l).sub y).congr_fun
    (g:=fun r ↦ (Rotation.weight q:ℂ) * ((coefficient q r:ℂ) * b^r))
    (fun r ↦ by rw [gap,target];ring)
  have h := u.tsum_eq
  rw [tsum_mul_left,←representation t.1.pos] at h
  linear_combination -h

public theorem approximation {z : ℕ → ℂ} (l : ∀ᶠ n in atTop, ‖z n‖ ≤ 1/1024) :
    Tendsto (fun n ↦ Inner.core (Deform.prime n) (z n) -
      (Rotation.weight (Deform.prime n):ℂ) * model (Deform.prime n) (z n)) atTop (𝓝 0) := by
  refine (gap_limit l).congr' ?_
  filter_upwards [l,ready] with n h t
  exact (identity t h).symm

public theorem transform_limit {z : ℕ → ℂ} (l : ∀ᶠ n in atTop, ‖z n‖ ≤ 1/1024)
    (u : ∀ᶠ n in atTop, z n ≠ 0) :
    Tendsto (fun n ↦ Inner.normalized (Deform.prime n) (z n) -
      (Rotation.weight (Deform.prime n):ℂ) * model (Deform.prime n) (z n)) atTop (𝓝 0) := by
  refine (approximation l).congr' ?_
  filter_upwards [l,ready,u] with n h t e
  have i := Disk.transform_eq t.1 (admissible t h)
  have a : (Forward.choose (Deform.prime n):ℂ) ≠ 0 := by exact_mod_cast (choose_pos _).ne'
  rw [Inner.core,Inner.normalized,neg_mul,neg_mul,←mul_neg,i]
  field_simp

end TracePair.Hyper

end
end MandelbrotArea.Periods.RadialSum
