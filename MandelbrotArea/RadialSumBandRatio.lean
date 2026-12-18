module

public import MandelbrotArea.RadialSumBandSum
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
# The limiting ratio of adjacent fixed-point contributions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Band

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public lemma A_zero (q : ℕ) : A q 0 = Forward.choose q := by rw [A,Forward.choose,add_zero]

public lemma adjacent (n k : ℕ) :
    (n+1+1).choose (k+1) * (k+1) * (n+1-k) = n.choose k * (n+1) * (n+1+1) := by
  rw [← Nat.add_one_mul_choose_eq,Nat.choose_mul_succ_eq n k]
  ring

public theorem A_step (t : 0 < q) (r : ℕ) :
    A q (r+1) * ((q:ℝ)+r) * (2*q+r+1) =
      A q r * (3*q+2*(r:ℝ)) * (3*q+2*r+1) := by
  have y := adjacent (q+2*(q+r-1)+1) (q+r-1)
  rw [show q+2*(q+r-1)+1+1-(q+r-1)=2*q+r+1 by omega,
    show q+2*(q+r-1)+1+1+1=q+2*(q+(r+1)-1)+1 by omega,
    show q+r-1+1=q+r by omega,show q+2*(q+r-1)+1+1=3*q+2*r by omega] at y
  rw [A,A,show q+(r+1)-1=q+r by omega]
  rw [show q+(r+1)-1=q+r by omega] at y
  rw [show q+2*(q+r)+1=3*q+2*r+1 by omega] at y ⊢
  exact_mod_cast y

@[expose] public def ratio (q r : ℕ) :=
  ((3*q+2*(r:ℝ)) * (3*q+2*r+1)) / (((q:ℝ)+r)*(2*q+r+1))

public lemma A_succ (t : 0 < q) (r : ℕ) : A q (r+1) = A q r * ratio q r := by
  rw [ratio,←mul_div_assoc,eq_div_iff (by positivity),←mul_assoc,←mul_assoc,A_step t]

public lemma ratio_bound (t : 0 < q) (r : ℕ) : ratio q r ≤ 6 := by
  rw [ratio,div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) q]

public theorem A_bound (t : 0 < q) (r : ℕ) : A q r / Forward.choose q ≤ 6^r := by
  induction r with
  | zero => rw [A_zero,div_self (choose_pos _).ne',pow_zero]
  | succ r ih =>
    rw [A_succ t,mul_div_right_comm,pow_succ]
    apply mul_le_mul ih (ratio_bound _ _)
    · unfold ratio;positivity
    · positivity
    exact t

public lemma linear_limit (a b : ℝ) :
    Tendsto (fun q : ℕ ↦ (a*(q:ℝ)+b)/q) atTop (𝓝 a) := by
  have l : Tendsto (fun q : ℕ ↦ (q:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have y := (l.const_mul b).const_add a
  rw [mul_zero,add_zero] at y
  refine y.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q t
  field_simp

public theorem ratio_limit (r : ℕ) :
    Tendsto (fun q ↦ ratio q r) atTop (𝓝 (9/2)) := by
  have e := ((linear_limit 3 (2*r)).mul (linear_limit 3 (2*r+1))).div
    ((linear_limit 1 r).mul (linear_limit 2 (r+1))) (by norm_num)
  rw [show (3:ℝ)*3/(1*2) = 9/2 by norm_num] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q t
  rw [Pi.div_apply,ratio,one_mul,add_assoc (3*(q:ℝ)),add_assoc (2*(q:ℝ)) r 1]
  field_simp

public theorem A_limit (r : ℕ) :
    Tendsto (fun q ↦ A q r / Forward.choose q) atTop (𝓝 ((9/2)^r)) := by
  induction r with
  | zero =>
    simpa only [A_zero,fun q ↦ div_self (choose_pos q).ne',pow_zero] using
      (tendsto_const_nhds (x:=(1:ℝ)) (f:=(atTop:Filter ℕ)))
  | succ r ih =>
    rw [pow_succ]
    refine (ih.mul (ratio_limit r)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q t
    rw [A_succ t,mul_div_right_comm]

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
