module

public import MandelbrotArea.RadialSumWeightedBands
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
# Odd and unweighted endpoints of the radial family
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
open Candidate.Parity

@[expose] public def masses := tail (fun U : ↑components ↦ padicValNat 2 (period U)) rest
@[expose] public def pieces := tail (padicValNat 2) Affine.balance

public theorem masses_zero (t : ℝ) : masses 0 t = outside t := by
  simp only [outside,masses,tail,amount,row,factor,Nat.zero_le,ite_true,Nat.sub_zero,tune]

public theorem pieces_zero (a : 0 ≤ t) (b : t ≤ 1) : pieces 0 t = change t := by
  simpa only [pieces,tail,factor,Nat.zero_le,ite_true,Nat.sub_zero,tune,change] using
    (balances (allowed Nat.prime_two a b)).tsum_eq

public theorem masses_continuous (k : ℕ) : ContinuousOn (masses k) (Icc 0 1) :=
  tail_continuous rest_total.summable _ k

public theorem pieces_continuous (k : ℕ) : ContinuousOn (pieces k) (Icc 0 1) :=
  tail_continuous balance_total.summable _ k

public theorem change_continuous : ContinuousOn change (Icc 0 1) :=
  (pieces_continuous 0).congr fun _ i ↦ (pieces_zero i.1 i.2).symm

public theorem areas_step (a : 0 ≤ t) (b : t ≤ 1) (k : ℕ) :
    masses k t = masses k 0 + t*masses (k+1) t :=
  tail_step rest_total.summable a b _ k

public theorem pieces_step (a : 0 ≤ t) (b : t ≤ 1) (k : ℕ) :
    pieces k t = pieces k 0 + t*pieces (k+1) t :=
  tail_step balance_total.summable a b _ k

public theorem odd_areas : masses 0 0 = oddPart := by
  unfold masses tail oddPart
  refine tsum_congr fun U ↦ ?_
  have a := padicValNat_dvd_iff_le (p:=2) (n:=1) (period_pos U).ne'
  rw [pow_one] at a
  rw [factor_zero,keep]
  by_cases u : 2 ∣ period U
  · simp [u,show padicValNat 2 (period U) ≠ 0 by omega]
  simp [u,show padicValNat 2 (period U) = 0 by omega]

public theorem start : change 0 = oddSum := by
  have s := factors (t:=0) le_rfl zero_le_one
  rw [change,defect,s.1,s.2,← show outside 0 = amount (tune 2 0) from rfl,
    ← masses_zero 0,odd_areas,oddSum,oddWeight,oddBase,top,scale]
  have q := Affine.positive
  field_simp
  ring

public theorem finish : change 1 = ∑' U, correction U := by
  have m := balances (allowed Nat.prime_two zero_le_one (le_refl 1))
  apply m.unique
  simpa only [tune,one_pow,one_mul] using balance_total

public theorem crossing (h : (∑' U, correction U) < 0) :
    ∃ t ∈ Ioo (0:ℝ) 1, change t = 0 :=
  intermediate_value_Ioo' zero_le_one change_continuous
    (show 0 ∈ Ioo (change 1) (change 0) by
      rw [finish,start]
      exact ⟨h,lt_trans (by norm_num) odd_positive⟩)

end Weighted

end
end MandelbrotArea.Periods.RadialSum
