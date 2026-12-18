module

public import MandelbrotArea.RadialSumJumpSignal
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
# Uniform annulus for inverse transforms at the deformed circles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Inner

open Susceptibility Rotation Deform Forward
open Real (circleAverage)
open Product (particle)
variable {u v : ℂ}

public lemma scale_lo (t : 0 < q) : ‖scaleAt q‖⁻¹ ≤ 16 := by
  have y : (q:ℝ) ≤ 2^q := by exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le
  rw [← pow_le_pow_iff_left₀ (by positivity : 0 ≤ ‖scaleAt q‖⁻¹)
    (by norm_num : (0:ℝ) ≤ 16) t.ne',inv_pow,scale_decay t,←inv_pow,inv_inv]
  simpa only [pow_right_comm (2:ℝ) q 4,show (2:ℝ)^4=16 by norm_num] using
    pow_le_pow_left₀ (Nat.cast_nonneg _) y 4

public lemma radius_lo (t : 0 < q) : ‖Deform.radius q‖⁻¹ ≤ 4 := by
  have y := scale_lo t
  rw [scaleAt,argument_norm _ norm_one,← inv_pow] at y
  exact (pow_le_pow_iff_left₀ (by positivity : 0 ≤ ‖Deform.radius q‖⁻¹) (by norm_num : (0:ℝ) ≤ 4)
    (by decide : (2:ℕ) ≠ 0)).mp (y.trans_eq (by norm_num : (16:ℝ) = 4^2))

public lemma radius_strict (t : q.Prime) : ‖Deform.radius q‖ < 1 := by
  have y : 1 < (q:ℝ) := by exact_mod_cast t.one_lt
  rw [Deform.radius,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by norm_num) (div_pos (Real.log_pos y) (by linarith))

public lemma chart_bound (t : q.Prime) (e : U ∈ Collar.block p) (h : ‖w‖ = 1) :
    ‖extended U (Deform.radius q ^ p * w)‖⁻¹ ≤ 16 := by
  have a := Collar.mem_block.mp e
  have l : ‖Deform.radius q ^ p * w‖ < 1 := by
    rw [norm_mul,h,mul_one,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (radius_strict t) (by rw [← a]; exact (period_pos _).ne' : p ≠ 0)
  by_cases d : p=1
  · have g := norm_sub_norm_le (2:ℂ) (Deform.radius q ^ p * w)
    rw [Complex.norm_ofNat] at g
    have b : ‖2 - Deform.radius q^p*w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [main_value (a.trans d) l.le,norm_div,norm_mul,Complex.norm_ofNat,inv_div,
      div_eq_mul_inv,mul_inv]
    have y : ‖Deform.radius q ^ p * w‖⁻¹ ≤ 4 := by rw [d,pow_one,norm_mul,h,mul_one];exact radius_lo t.pos
    calc
      _ ≤ (4:ℝ)*(4*1) := by gcongr
      _ = 16 := by norm_num
  have y : 1 < period U := by have := period_pos U; omega
  have b := (LogMean.Cubic.reciprocal_schur y).bound _ (mem_ball_zero_iff.mpr l)
  rw [LogMean.Cubic.reciprocal,norm_inv,norm_mul,Complex.norm_ofNat,mul_inv,
    inv_mul_le_iff₀ (by norm_num),mul_one] at b
  exact b.trans (by norm_num)

public lemma annulus (t : q.Prime) (e : U ∈ Collar.block p) (d : V ∈ Collar.block p)
    (h : ‖v‖ = 1) (l : ‖w‖ = 1) :
    factorAt (Deform.radius q^p) v U V w ≠ 0 ∧ ‖factorAt (Deform.radius q^p) v U V w‖⁻¹ ≤ 256 := by
  have b := ((radius_inside t.pos).pow p).mul (Deform.inside l)
  rw [factorAt]
  refine ⟨mul_ne_zero (Deform.point_ne U b) ((map_ne_zero (starRingEnd ℂ)).mpr
    (Deform.point_ne V (b.turn h))),?_⟩
  rw [norm_mul,Complex.norm_conj,mul_inv,mul_left_comm v]
  have y := chart_bound t d (w:=v*w) (by rw [norm_mul,h,l,mul_one])
  exact (mul_le_mul (chart_bound t e l) y (by positivity) (by norm_num)).trans_eq (by norm_num)

end TracePair.Inner

end
end MandelbrotArea.Periods.RadialSum
