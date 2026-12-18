module

public import MandelbrotArea.RadialSumHyperCoefficient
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
# The error of the hypergeometric approximation in each order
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

@[expose] public def actual (q r : ℕ) :=
  (π:ℂ)/60 * (q:ℂ)^3 * Deform.test q (Inner.power (q+r)) / Forward.choose q

@[expose] public def target (q r : ℕ) := (Rotation.weight q:ℂ) * (coefficient q r:ℂ)

@[expose] public def gap (q r : ℕ) := actual q r - target q r

public lemma actual_eq (t : 0 < q) (r : ℕ) :
    actual q r = Band.normalized q r * (q:ℂ)^r := by
  rw [actual,Band.normalized,div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast t.ne'))]

public lemma target_eq (t : 0 < q) (r : ℕ) :
    target q r = (Band.factor q r:ℂ) * (q:ℂ)^r := by
  have a : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  rw [target,coefficient,Band.factor]
  push_cast
  field_simp

public lemma actual_bound (t : q.Prime) (r : ℕ) :
    ‖actual q r‖ ≤ 452 * (q:ℝ)^5 * (↑(q+r):ℝ)^10 * Disk.rate q^(q+r) / Forward.choose q := by
  rw [actual,norm_div,norm_mul,norm_mul,norm_div,norm_pow,Complex.norm_real,Complex.norm_real,
    Complex.norm_ofNat,Complex.norm_natCast,Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (choose_pos _).le]
  refine div_le_div_of_nonneg_right ?_ (choose_pos _).le
  refine (mul_le_mul_of_nonneg_left (Disk.test_bound t _) (by positivity)).trans_eq ?_
  field_simp
  ring

public lemma target_bound (t : 0 < q) (r : ℕ) : ‖target q r‖ ≤ 6^r * D q r := by
  rw [target,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
    (coefficient_pos t _).le,Real.norm_of_nonneg (Rotation.weight_pos _).le]
  refine (mul_le_of_le_one_left (coefficient_pos t _).le (Rotation.weight_bound _)).trans ?_
  rw [coefficient]
  have a := choose_pos q
  have b := A_pos q r
  have l : (q:ℝ)/(q+r) ≤ 1 := (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (by positivity) l).trans (A_bound t r)) (D_pos _ _).le

public theorem gap_bound (t : Window q r) :
    ‖gap q r‖ ≤ 405/2 * Forward.relative 11 q * 8^r * D q r := by
  have h : (q:ℝ) ≠ 0 := by exact_mod_cast t.pos.ne'
  rw [gap,actual_eq t.pos,target_eq t.pos,←sub_mul,norm_mul,norm_pow,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_right (normalized_error t) (by positivity)).trans_eq ?_
  rw [mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ h)]

end TracePair.Hyper

end
end MandelbrotArea.Periods.RadialSum
