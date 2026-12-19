module

public import MandelbrotArea.RadialSumWeightedBandSigns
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
# Period classes of the absolutely summable corrections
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
namespace Band

public theorem divisible (k : ℕ) :
    HasSum (fun n : ℕ ↦ if 2^k ∣ n then Affine.balance n else 0) (pieces k 1) := by
  apply (tail_sum balance_total.summable zero_le_one (le_refl 1) (padicValNat 2) k).congr_fun
  intro n
  rcases n.eq_zero_or_pos with rfl|h
  · simp [balance_zero]
  simp only [factor,one_pow,ite_mul,one_mul,zero_mul,padicValNat_dvd_iff_le h.ne']

public theorem layer (k : ℕ) :
    HasSum (fun n : ℕ ↦ if 2^k ∣ n ∧ ¬ 2^(k+1) ∣ n then Affine.balance n else 0)
      (pieces k 0) := by
  have g : pieces k 0 = pieces k 1 - pieces (k+1) 1 := by
    linarith only [pieces_step zero_le_one (le_refl 1) k]
  rw [g]
  apply ((divisible k).sub (divisible (k+1))).congr_fun
  intro n
  by_cases p : 2^(k+1) ∣ n
  · have s : 2^k ∣ n := (pow_dvd_pow 2 (Nat.le_succ k)).trans p
    simp [p,s]
  simp [p]

public theorem first_pair :
    HasSum (fun n : ℕ ↦ if ¬ 4 ∣ n then Affine.balance n else 0)
      (pieces 0 0 + pieces 1 0) := by
  apply ((layer 0).add (layer 1)).congr_fun
  intro n
  norm_num
  split_ifs <;> first | omega | simp_all only [zero_add,add_zero]

public theorem complement :
    HasSum (fun n : ℕ ↦ if n % 8 ≠ 4 then Affine.balance n else 0)
      (pieces 0 0 + pieces 1 0 + pieces 3 1) := by
  apply (first_pair.add (divisible 3)).congr_fun
  intro n
  norm_num
  split_ifs <;> first | omega | simp_all only [zero_add,add_zero]

public theorem Estimates.outside (h : Estimates) (v : volume.real attracting ≤ 1.5065918956) :
    0.00000983569765 < (∑' n : ℕ, if n % 8 ≠ 4 then Affine.balance n else 0) := by
  rw [complement.tsum_eq]
  linarith only [h.low,h.three v]

end Band

end Weighted

end
end MandelbrotArea.Periods.RadialSum
