module

public import MandelbrotArea.RadialSumLogOdd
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
# The q-digamma contribution from squaring the odd correction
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

/-- Lambert expansion of the q-digamma function at positive integer arguments.
See Yang and Tian, Filomat 39 (2025), equation (4). -/
@[expose] public def psiTerm (x : ℝ) (m j : ℕ) := (x^(j+1))^m/(1-x^(j+1))

@[expose] public def qDigamma (x : ℝ) (m : ℕ) :=
  -Real.log (1-x) + Real.log x * ∑' j, psiTerm x m j

public lemma summable_psi (a : 0 < x) (b : x < 1) (t : 0 < m) :
    Summable (psiTerm x m) := by
  apply Summable.of_nonneg_of_le _ _ (((summable_geometric_of_lt_one a.le b).mul_right x).div_const (1-x))
  · intro j
    exact div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ a.le b.le))
  intro j
  have d := pow_le_of_le_one a.le b.le (Nat.succ_ne_zero j)
  rw [psiTerm,← pow_succ]
  exact div_le_div₀ (by positivity) (pow_le_of_le_one (by positivity) (d.trans b.le) t.ne')
    (by linarith) (sub_le_sub_left d 1)

public theorem psi_sum (a : 0 < x) (b : x < 1) (t : 0 < m) :
    HasSum (psiTerm x m) ((qDigamma x m + Real.log (1-x)) / Real.log x) := by
  rw [qDigamma,neg_add_cancel_comm,mul_div_cancel_left₀ _ (Real.log_neg a b).ne]
  exact (summable_psi a b t).hasSum

public lemma square_odd (m : ℕ) :
    (delta (oddIndex m))^2 / ((row (oddIndex m)).card:ℝ) =
      81/30976 * psiTerm (1/4) 3 m := by
  have a : (1/4:ℝ)^(m+1) ≠ 0 := by positivity
  have b : (4:ℝ)^(m+1) - 1 = (1-(1/4)^(m+1))/(1/4)^(m+1) := by
    rw [sub_div,div_self a,one_div,← inv_pow]
    norm_num
  have e : (1/4:ℝ)^(oddIndex m) = ((1/4:ℝ)^(m+1))^2*(1/4) := by
    rw [oddIndex,pow_succ,mul_comm 2 (m+1),pow_mul]
  rw [delta_odd,mul_pow,square_scale,odd_count,b,div_div_eq_mul_div,e,psiTerm]
  ring

public theorem psi :
    HasSum (fun n ↦ (delta n)^2 / ((row n).card:ℝ))
      (81/30976 * ((qDigamma (1/4) 3 + Real.log (3/4)) / Real.log (1/4))) := by
  apply (odd_injective.hasSum_iff (fun n h ↦ by simp [delta_support h])).mp
  have e := psi_sum (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by norm_num : 0 < 3)
  rw [show (1-1/4:ℝ)=3/4 by norm_num] at e
  exact (e.mul_left (81/30976)).congr_fun square_odd

/-- Complete squared-mean contribution of the quadratic test, without π. -/
@[expose] public def lensValue := 324/121 * value +
  243/968 * (Real.log (5/3)/2 - 1/4) +
  81/30976 * ((qDigamma (1/4) 3 + Real.log (3/4)) / Real.log (1/4))

public theorem lens_total : HasSum (Test.mass lensMean) lensValue :=
  (((masses.mul_left (324/121)).add cross).add psi).congr_fun lens_mass

public theorem lens_area : volume.real attracting =
    7*π/16 + π*lensValue + (∑' n, π * Test.variation lens lensMean n) +
      ∑' U, Test.leftover lens U :=
  Test.area_parts lens_admissible lens_mean lens_total

public theorem lens_unweighted_sum :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((7*π/16 + π*lensValue + (∑' n, π * Test.variation lens lensMean n) +
        ∑' U, Test.leftover lens U : ℝ) : ℂ) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e,lens_area]

end LogMean

end
end MandelbrotArea.Periods.RadialSum
