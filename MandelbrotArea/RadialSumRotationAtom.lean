module

public import MandelbrotArea.RadialSumRotationEuler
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
# Common weight of the identity in the angular averages
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

@[expose] public def unitary (p d : ℕ) :=
  if Nat.Coprime d p then LogMean.mu d else 0

@[expose] public def coefficient (p d : ℕ) : ℂ :=
  (weight (p*d):ℂ) * unitary p d / d

public lemma unitary_bound (p d : ℕ) : ‖unitary p d‖ ≤ 1 := by
  rw [unitary]
  split
  · exact LogMean.Common.mu_le _
  simp

public lemma coefficient_bound (p d : ℕ) : ‖coefficient p d‖ ≤ 1/(d:ℝ) := by
  rw [coefficient,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos _).le,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (weight_pos _).le
    (unitary_bound _ _)).trans (weight_bound _)) (by positivity)

public lemma coefficient_eq (p d : ℕ) :
    coefficient p d / d = ((weight p * localSeries p d : ℝ) : ℂ) := by
  rw [coefficient,div_div,← sq,unitary,localSeries]
  by_cases t : Nat.Coprime d p
  · rw [ite_eq_left t,ite_eq_left t,weight_mul t.symm,LogMean.mu]
    push_cast
    ring
  simp [t]

public theorem atom (t : 0 < p) :
    HasSum (fun d : ℕ ↦ coefficient p d / d) ((π:ℂ)^2/15) := by
  have e := (series_norm p).of_norm.hasSum.mul_left (weight p)
  rw [factor_total t] at e
  have y := Complex.hasSum_ofReal.mpr e
  rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat] at y
  exact y.congr_fun (coefficient_eq p)

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
