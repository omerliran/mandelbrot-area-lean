module

public import MandelbrotArea.RadialSumCompareRise
public import MandelbrotArea.RadialSumCompareStair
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
# The exact two binomial normalizations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma positive_main (q r : ℕ) : 0 < Band.main q r := by
  rw [Band.main]
  have := Band.D_pos q r
  positivity

public lemma positive_fixed (q r : ℕ) : 0 < Band.fixed q r := by
  rw [Band.fixed]
  have := Band.A_pos q r
  positivity

public lemma main_step (t : 0 < q) (r : ℕ) :
    (↑(q+r):ℝ) * (stair (q+r) q - stair (q+r) (q+1)) = (q:ℝ)*Band.main q r := by
  rw [stair_step (by omega) (Nat.le_add_right _ _),Nat.add_sub_cancel_left,Band.main,Band.D_eq]
  ring

public lemma main_exact (t : 0 < q) (r : ℕ) :
    (↑(q+r):ℝ) * stair (q+r) q = (2*↑(q+r)-q:ℝ)*Band.main q r := by
  have a := main_step t r
  have b := stair_next (by omega : 0 < q+r) (Nat.le_add_right q r)
  apply mul_left_cancel₀ (by exact_mod_cast t.ne' : (q:ℝ) ≠ 0)
  linear_combination (2*↑(q+r)-q:ℝ)*a + (↑(q+r):ℝ)*b

public lemma stair_bounds (t : 0 < q) (r : ℕ) :
    Band.main q r ≤ stair (q+r) q ∧ stair (q+r) q ≤ 2*Band.main q r := by
  have h := positive_main q r
  have y : (q:ℝ) ≤ ↑(q+r) := by exact_mod_cast Nat.le_add_right q r
  have a : (0:ℝ) < ↑(q+r) := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ a
    rw [main_exact t]
    exact mul_le_mul_of_nonneg_right (by linarith) h.le
  apply le_of_mul_le_mul_left _ a
  rw [main_exact t,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) h.le

public lemma fixed_exact (t : 0 < q) (r : ℕ) :
    (↑(q+r):ℝ)*rise (q+r) q = (2*↑(q+r)+q:ℝ)*Band.fixed q r := by
  have y := Nat.add_one_mul_choose_eq (q+2*(q+r-1)+1) (q+r-1)
  rw [Nat.sub_add_cancel (show 1 ≤ q+r by omega),
    show q+2*(q+r-1)+1+1=2*(q+r)+q by omega] at y
  have b : (2*↑(q+r)+q:ℝ)*Band.A q r = ((2*(q+r)+q).choose (q+r):ℝ) * ↑(q+r) := by
    rw [Band.A]
    exact_mod_cast y
  rw [rise,Band.fixed,inv_pow,← mul_assoc,mul_right_comm _ ((2:ℝ)^q)⁻¹,b]
  ring

public lemma rise_bound (t : 0 < q) (r : ℕ) : rise (q+r) q ≤ 3*Band.fixed q r := by
  have y : (q:ℝ) ≤ ↑(q+r) := by exact_mod_cast Nat.le_add_right q r
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ↑(q+r))
  rw [fixed_exact t,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (positive_fixed _ _).le

public lemma main_fixed (q r : ℕ) :
    Band.main q r * Band.fixed q r = Band.A q r * Band.D q r := by
  rw [Band.main,Band.fixed,inv_pow]
  field_simp

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
