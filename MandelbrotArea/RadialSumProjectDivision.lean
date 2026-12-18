module

public import MandelbrotArea.RadialSumProjectLinear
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
# Finite rational recurrences for reversed orbit coefficients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open LogMean.Post

@[expose] public def orbitJet : ℕ → ℕ → ℚ
  | 0,j => if j = 0 then 1 else 0
  | n+1,j =>
      (∑ i ∈ Finset.range (j+1), orbitJet n i * orbitJet n (j-i)) +
        if j = degreeOffset (n+1) then 1 else 0

public lemma constant (j : ℕ) : coeff (fun _ ↦ 1) j = if j = 0 then 1 else 0 := by
  simpa only [pow_zero] using Potential.monomial 0 j

public theorem orbitJet_eq (n j : ℕ) : (orbitJet n j:ℂ) = coeff (reverseOrbit n) j := by
  induction n generalizing j with
  | zero =>
    change (orbitJet 0 j:ℂ) = coeff (fun _ ↦ 1) j
    rw [orbitJet,constant]
    split <;> simp
  | succ n ih =>
    have h : reverseOrbit (n+1) =
        fun z ↦ reverseOrbit n z * reverseOrbit n z + z ^ degreeOffset (n+1) :=
      funext fun z ↦ by rw [reverseOrbit,sq]
    have d := reverse_analytic n
    have w : AnalyticAt ℂ (fun z : ℂ ↦ z ^ degreeOffset (n+1)) 0 := analyticAt_id.fun_pow _
    rw [orbitJet,h,coeff_add (d.fun_mul d) w,coeff_mul d d,
      Potential.monomial,Rat.cast_add,Rat.cast_sum]
    simp only [Rat.cast_mul,ih]
    split <;> simp

@[expose] public def divide (D A : ℕ → ℚ) (j : ℕ) : ℚ :=
  A j - ∑ i ∈ Finset.range j, if _ : i < j then D (j-i) * divide D A i else 0
termination_by j

public lemma divide_step (D A : ℕ → ℚ) (j : ℕ) :
    divide D A j = A j - ∑ i ∈ Finset.range j, D (j-i) * divide D A i := by
  rw [divide]
  congr 1
  exact Finset.sum_congr rfl fun i h ↦ dite_eq_left (Finset.mem_range.mp h)

public theorem divide_eq {D A : ℕ → ℚ} (h : AnalyticAt ℂ f 0) (t : AnalyticAt ℂ g 0)
    (e : g 0 = 1) (d : ∀ i, (D i:ℂ) = coeff g i)
    (l : ∀ i, (A i:ℂ) = coeff (fun z ↦ f z * g z) i) (j : ℕ) :
    (divide D A j:ℂ) = coeff f j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [divide_step,Rat.cast_sub,l,coeff_mul h t,Finset.sum_range_succ,Nat.sub_self,
      Reversion.zero,e,mul_one,Rat.cast_sum,sub_eq_iff_eq_add,add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i y ↦ by
      rw [Rat.cast_mul,d,ih _ (Finset.mem_range.mp y),mul_comm]

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
