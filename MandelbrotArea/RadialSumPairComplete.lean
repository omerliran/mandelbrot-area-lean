module

public import MandelbrotArea.RadialSumPairCutoff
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
# Full pairing moments have a certified exponential cutoff in period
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

@[expose] public def full (j : ℕ) : ℝ := ⨆ n, (average n j:ℝ)
@[expose] public def capped (P j : ℕ) := ⨆ n, cutoff P n j

public lemma global_bound (n j : ℕ) : (average n j:ℝ) ≤ exponent ^ j :=
  (average_bound n j).trans (pow_le_pow_left₀ (budget_pos n).le (budget_le n) _)

public lemma full_bound (j : ℕ) : full j ≤ exponent ^ j :=
  ciSup_le (fun n ↦ global_bound n j)

public theorem full_limit (j : ℕ) :
    Tendsto (fun n ↦ (average n j:ℝ)) atTop (𝓝 (full j)) := by
  refine tendsto_atTop_ciSup (fun n m h ↦ ?_) ⟨exponent ^ j,?_⟩
  · exact_mod_cast average_mono j h
  rintro _ ⟨n,rfl⟩
  exact global_bound n j

public lemma average_le (n j : ℕ) : (average n j:ℝ) ≤ full j := by
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (full_limit j)
    ((eventually_ge_atTop n).mono fun m b ↦ by
      change (average n j:ℝ) ≤ (average m j:ℝ)
      exact_mod_cast average_mono j b)

public lemma capped_bound (P j : ℕ) : capped P j ≤ full j :=
  ciSup_le (fun n ↦ (cutoff_bounds P n j).2.trans (average_le n j))

public theorem capped_limit (P j : ℕ) :
    Tendsto (fun n ↦ cutoff P n j) atTop (𝓝 (capped P j)) := by
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ ?_) ⟨full j,?_⟩
  · rw [cutoff]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg ?_ (cutoff_bounds P n _).1) (Nat.cast_nonneg _))
    unfold truncateWeight
    split_ifs
    · exact weight_nonneg _ _
    exact le_rfl
  rintro _ ⟨n,rfl⟩
  exact (cutoff_bounds P n j).2.trans (average_le n j)

public theorem period_error {P : ℕ} (a : 3 ≤ P) (j : ℕ) :
    0 ≤ full j - capped P j ∧
    2^(P-2) * (full j - capped P j) ≤ exponent ^ j - 1 := by
  refine ⟨sub_nonneg.mpr (capped_bound P j),?_⟩
  exact le_of_tendsto_of_tendsto' (((full_limit j).sub (capped_limit P j)).const_mul _)
    ((budget_limit.pow j).sub_const 1) (fun n ↦ cutoff_error a n j)

public theorem growth_rate :
    Tendsto (fun j ↦ (full j)^((j:ℝ)⁻¹)) atTop (𝓝 exponent) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' rate tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun j ↦ Real.rpow_le_rpow (diagonal_pos j).le
      (average_le j j) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with j t
  have l := (diagonal_pos j).le.trans (average_le j j)
  exact (Real.rpow_le_rpow l (full_bound j) (show 0 ≤ (j:ℝ)⁻¹ by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast exponent_pos.le t.ne')

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
