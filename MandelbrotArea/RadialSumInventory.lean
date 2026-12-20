module

public import MandelbrotArea.RadialSumPairCycleCount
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
# Counting every attracting component through period twenty-one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.RadialSum.Inventory
noncomputable section
open Susceptibility TracePair.Means

variable {n p k : ℕ}

/-- Row zero is unused. -/
@[expose] public def counts : List ℕ :=
  [0, 1, 1, 3, 6, 15, 27, 63, 120, 252, 495, 1023, 2010, 4095, 8127,
   16365, 32640, 65535, 130788, 262143, 523770, 1048509]

@[expose] public def size (n : ℕ) : ℕ := counts[n]?.getD 0

public theorem checks :
    ∀ p ∈ Finset.Icc 1 21, (∑ d ∈ p.divisors, size d) = 2^(p-1) := by
  decide +kernel

public theorem correct (a : 0 < p) (b : p ≤ 21) :
    TracePair.Arithmetic.count p = size p := by
  have H : (TracePair.Arithmetic.count p : ℤ) = (size p : ℤ) := by
    refine divisor_unique (F:=fun i ↦ (TracePair.Arithmetic.count i : ℤ))
      (G:=fun i ↦ (size i : ℤ)) a ?_ (dvd_refl p)
    intro j h
    have w := Nat.pos_of_dvd_of_pos h a
    rw [← Nat.cast_sum,← Nat.cast_sum,all_count w,
      checks j (Finset.mem_Icc.mpr ⟨w,(Nat.le_of_dvd a h).trans b⟩)]
  exact_mod_cast H

public theorem exact_card (a : 0 < p) (b : p ≤ 21) :
    (exactCenters p).card = size p := (center_card p).trans (correct a b)

public theorem block_card (a : 0 < p) (b : p ≤ 21) :
    (Collar.block p).card = size p := by
  have h := exact_card a b
  rw [centers_eq,Finset.card_image_of_injective _ Tip.inject_central] at h
  exact h

public theorem total_count :
    (∑ p ∈ Finset.Icc 1 21, (Collar.block p).card) = 2095988 := by
  have E : (∑ p ∈ Finset.Icc 1 21, size p) = 2095988 := by decide +kernel
  exact (Finset.sum_congr rfl (fun p h ↦ block_card (Finset.mem_Icc.mp h).1
    (Finset.mem_Icc.mp h).2)).trans E

end
end MandelbrotArea.Periods.RadialSum.Inventory
