module

public import MandelbrotArea.RadialSumDiskSeries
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
# Exponential decay throughout the disk of radius one sixteenth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Disk

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public lemma vanish_bound (d : ℕ) {L : ℝ} (a : 1 ≤ ‖w‖) (t : q.Prime)
    (l : ‖w‖*‖b‖*rate q ≤ L) (e : L < 1) :
    ‖w^q * (q:ℂ)^d * transform q b‖ ≤
      ∑' m : ℕ, 27120/π * (↑(m+q):ℝ)^(12+d) * L^(m+q) := by
  have := rate_pos t.pos
  have u : 0 ≤ L := le_trans (by positivity) l
  have h : ‖L‖ < 1 := by rw [Real.norm_of_nonneg u]; exact e
  have y := (summable_pow_mul_geometric_of_norm_lt_one (12+d) h).mul_left (27120/π)
  have g : ‖b‖ * rate q < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg b) a) (by positivity)) (l.trans_lt e)
  have z := (series_offset t g).mul_left (w^q * (q:ℂ)^d)
  rw [mul_neg] at z
  rw [←norm_neg,←z.tsum_eq]
  refine (norm_tsum_le_tsum_norm z.summable.norm).trans
    (z.summable.norm.tsum_le_tsum ?_ ?_)
  · intro m
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,norm_mul,norm_pow,add_comm m q]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (test_bound t _) (by positivity))
      (by positivity : 0 ≤ ‖w‖^q * (q:ℝ)^d)).trans ?_
    have i : (q:ℝ) ≤ ↑(q+m) := Nat.cast_le.mpr (Nat.le_add_right _ _)
    have j := pow_le_pow_right₀ a (Nat.le_add_right q m)
    calc
      _ ≤ ‖w‖^(q+m) * (↑(q+m):ℝ)^d *
          (‖b‖^(q+m)*(27120/π * (↑(q+m):ℝ)^2 * (↑(q+m):ℝ)^10 * rate q^(q+m))) := by
        gcongr
      _ = 27120/π * (↑(q+m):ℝ)^(12+d) * (‖w‖*‖b‖*rate q)^(q+m) := by
        rw [mul_pow,mul_pow,pow_add (↑(q+m):ℝ)];ring
      _ ≤ _ := by gcongr
  · have o := (summable_nat_add_iff q).mpr y
    refine o.congr fun m ↦ ?_
    ring

public theorem decay (d : ℕ) {z : ℕ → ℂ} (a : 1 ≤ ‖w‖)
    (l : ∀ᶠ n in atTop, ‖w‖*‖z n‖ ≤ B) (e : B < 1/16) :
    Tendsto (fun n ↦ w^(Deform.prime n) * (Deform.prime n:ℂ)^d *
      transform (Deform.prime n) (z n)) atTop (𝓝 0) := by
  obtain ⟨L,h,u⟩ := exists_between (show B*16 < 1 by linarith)
  have y := tendsto_sum_nat_add (fun m : ℕ ↦ 27120/π * (m:ℝ)^(12+d) * L^m)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (y.comp prime_tendsto))
  filter_upwards [l,prime_tendsto.eventually ((rate_limit.const_mul B).eventually_lt_const h)] with n i g
  exact vanish_bound _ a (is_prime n)
    ((mul_le_mul_of_nonneg_right i (rate_pos (is_prime n).pos).le).trans g.le) u

public theorem vanish (d : ℕ) {z : ℕ → ℂ}
    (l : ∀ᶠ n in atTop, ‖z n‖ ≤ B) (e : B < 1/16) :
    Tendsto (fun n ↦ (Deform.prime n:ℂ)^d * transform (Deform.prime n) (z n))
      atTop (𝓝 0) := by
  have h : ∀ᶠ n in atTop, ‖(1:ℂ)‖ * ‖z n‖ ≤ B := by simpa using l
  simpa only [one_pow,one_mul] using decay d norm_one.ge h e

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
