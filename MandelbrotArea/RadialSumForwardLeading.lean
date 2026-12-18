module

public import MandelbrotArea.RadialSumForwardWeight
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
# The coefficient of the weighted trace at the return order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

public lemma nonedge (t : 0 < n) (u : m+2 ≠ p) :
    coeff (entry p n m m) n = 0 := by
  rcases lt_trichotomy m p with b|rfl|b
  · exact lower_entry b u t
  · rw [central,coeff,iteratedDeriv_const,ite_eq_right t.ne',zero_div]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [above_zero b,zero]

public lemma diagonal_analytic (p n : ℕ) : AnalyticAt ℂ (diagonal p n) 0 :=
  Finset.analyticAt_fun_sum _ fun m _ ↦ entry_analytic p n m m

public theorem leading (t : 0 < n) (u : p < 2^n) :
    coeff (diagonal p n) n = if p=0 then 0 else growth p ^ n := by
  rw [show diagonal p n = fun c ↦ ∑ m ∈ Finset.range (2^n), entry p n m m c from rfl,
    LogMean.Post.Laurent.sum_coeff _ (fun m ↦ entry p n m m) (fun _ _ ↦ entry_analytic _ _ _ _)]
  rcases p with _|(_|p)
  · rw [ite_eq_left rfl]
    exact Finset.sum_eq_zero fun m _ ↦ nonedge t (by omega)
  · simp only [Nat.zero_add,Nat.succ_ne_zero,↓reduceIte,growth,Nat.cast_one,sub_self,mul_zero,
      zero_pow t.ne']
    exact Finset.sum_eq_zero fun m _ ↦ nonedge t (by omega)
  rw [ite_eq_right (show p+2 ≠ 0 by omega),
    Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (show p < 2^n by omega)),edge rfl]
  exact fun m _ e ↦ nonedge t (by omega)

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
