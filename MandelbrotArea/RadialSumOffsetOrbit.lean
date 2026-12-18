module

public import MandelbrotArea.RadialSumProjectRealResidues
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
# The reciprocal derivative rows are polynomials at every fixed offset
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

local notation "cf" => PowerSeries.coeff
@[expose] public def entry (i : ℕ) (z : ℂ) := Susceptibility.reversed z i
@[expose] public def logEntry (i : ℕ) (z : ℂ) := extract i (Susceptibility.reversed z)

@[expose] public def table := Laurent.collect entry
@[expose] public def moments := Laurent.collect logEntry

public lemma table_coeff (n j : ℕ) : cf n (cf j table) = coeff (entry n) j :=
  Laurent.collect_eq _ _ _

public lemma entry_at (n : ℕ) : AnalyticAt ℂ (entry n) 0 := reversed_at _

public lemma lower (n : ℕ) : n ≤ degreeOffset n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [degreeOffset]; omega

public lemma sparse (h : j+1 < n) : cf n (cf j table) = 0 := by
  rw [table_coeff]
  unfold entry
  rw [← Project.inverseJet_eq]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [Project.inverseJet,Project.divide_step,Rat.cast_sub,Rat.cast_mul,
      ite_eq_right (show ¬ degreeOffset n ≤ j by have := lower n; omega),Rat.cast_zero,mul_zero,
      Rat.cast_sum,Finset.sum_eq_zero,sub_zero]
    intro i e
    rw [Rat.cast_mul,← Project.inverseJet,ih _ (Finset.mem_range.mp e)
      (by rw [Finset.mem_range] at e; omega),mul_zero]

public lemma base_coeff (n : ℕ) :
    cf n (cf 0 table) = if n = 0 then 1 else if n = 1 then (2:ℂ)⁻¹ else 0 := by
  match n with
  | 0 => rw [table_coeff,Reversion.zero]; rfl
  | 1 =>
    rw [table_coeff,Reversion.zero]
    simp [entry,Susceptibility.reversed,degreeOffset,reverseOrbit]
  | n+2 => rw [sparse (show 0+1<n+2 by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

public lemma row (n : ℕ) :
    (fun z ↦ ∑ i ∈ Finset.range (n+1), logEntry i z * entry (n-i) z) =
      fun z ↦ (n:ℂ) * entry n z := by
  funext z
  rw [Finset.sum_range_succ,Nat.sub_self,show entry 0 z = 1 from rfl,mul_one]
  exact add_eq_of_eq_sub' (extract_rec n (show Susceptibility.reversed z 0 = 1 from rfl))

public theorem moment_equation : moments * table = Laurent.right table := by
  ext j n
  rw [moments,table,Laurent.collect_mul logEntry _ Project.extracted_at entry_at,row,
    Reversion.scale (entry_at _),Laurent.right_coeff,euler_coeff,Laurent.collect_eq]

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
