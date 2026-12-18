module

public import MandelbrotArea.RadialSumPairWall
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
# The critical power coefficient in every period and Taylor order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

/-- Count the primitive cycles lost at each possible halving of the period. -/
@[expose] public def deficit (p : ℕ) : ℕ :=
  if _h : p = 0 then 0
  else if Even p then Arithmetic.count (p/2) + deficit (p/2) else 0
termination_by p
decreasing_by omega

public theorem deficit_double (t : 0 < p) :
    deficit (2*p) = Arithmetic.count p + deficit p := by
  rw [deficit,dite_eq_right (by omega),ite_eq_left (even_two_mul _),Nat.mul_div_cancel_left _ (by decide)]

public theorem sign_eq (t : 0 < p) : sign p = -(deficit p:ℂ) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases v : Even p
    · obtain ⟨q,e⟩ := v
      have l : 0 < q := by omega
      have b : 2*q = p := by omega
      rw [← b,deficit_double l,recursion l,ih q (by omega) l]
      push_cast
      ring
    rw [sign,ite_eq_right v,deficit,dite_eq_right t.ne',ite_eq_right v,Nat.cast_zero,neg_zero]

public theorem critical_mean (t : 0 < p) (u : 0 < k) (b : p*k = 2*m) :
    chartPower p k m = (-4:ℂ)⁻¹^m *
      (if Even k then (Arithmetic.count p:ℂ) else -(deficit p:ℂ)) := by
  have e : p ∣ m ↔ Even k := by
    constructor
    · rintro ⟨d,rfl⟩
      refine ⟨d,Nat.eq_of_mul_eq_mul_left t ?_⟩
      rw [b]
      ring
    rintro ⟨d,rfl⟩
    refine ⟨d,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
    rw [← b]
    ring
  apply mul_left_cancel₀ (show (-4:ℂ)^m ≠ 0 by norm_num)
  rw [term t u b,sign_eq t,inv_pow,← mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul]
  simp only [e]
  split_ifs <;> ring

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
