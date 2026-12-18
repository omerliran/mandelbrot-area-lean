module

public import MandelbrotArea.RadialSumSaddleScale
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
# Matching exponential bounds at a common binomial maximum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Saddle

open Susceptibility Rotation Forward Transfer Deform Compare
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public theorem raw_upper (h : x ∈ Ioo 0 1) (t : 0 < q) (r : ℕ) :
    raw q r (location x) ≤ slope x ^ q := by
  let m := q+r
  have y : q ≤ m := Nat.le_add_right _ _
  have u : (q:ℝ) ≤ m := by exact_mod_cast y
  have b := h.1
  have c := sub_pos.mpr h.2
  have g : (q:ℝ)*m ≤ (2*m+q:ℝ)*(2*m-q:ℝ) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have a : 0 < (q:ℝ)*m := by unfold m;positivity
  apply le_of_mul_le_mul_left _ (a.trans_le g)
  rw [identity h t]
  have d := slope_pos h
  refine mul_le_mul g ?_ (mul_nonneg (mul_nonneg (by positivity) (coin_nonneg (by positivity) _ _))
    (coin_nonneg c _ _)) (a.trans_le g).le
  exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (coin_nonneg (by positivity) _ _))
    (coin_le c (by omega))).trans (mul_le_of_le_one_right (by positivity)
      (coin_le (by positivity) (by omega)))

public lemma max_pair (h : x ∈ Ioo 0 1) (t : 0 < q)
    (a : (m:ℝ) ≤ (q:ℝ)/x) (b : (q:ℝ)/x < m+1) (y : q ≤ m) :
    1 ≤ (4*m:ℝ)^2 * (coin (1+x) (2*m+q) m * coin (1-x) (2*m-q) m) := by
  have c := (le_div_iff₀ h.1).mp a
  have d := (div_lt_iff₀ h.1).mp b
  have j : (1:ℝ) ≤ q := by exact_mod_cast t
  have u : (q:ℝ) ≤ m := by exact_mod_cast y
  have v := sub_pos.mpr h.2
  have w := h.1
  have z : (↑(2*m-q):ℝ)=2*m-q := by rw [Nat.cast_sub (by omega : q ≤ 2*m)];push_cast;rfl
  have g : (↑(2*m+q):ℝ)=2*m+q := by push_cast;rfl
  have l := peak (m:=m) (by positivity : 0 < 1+x) (by omega : m ≤ 2*m+q)
    (by rw [g];linarith) (by rw [g];linarith)
  have r := peak (m:=m) v (by omega : m ≤ 2*m-q) (by rw [z];linarith)
    (by rw [z];linarith)
  have s := l.trans (mul_le_mul_of_nonneg_right (by rw [g];linarith :
    (↑(2*m+q):ℝ)+1 ≤ 4*m) (coin_nonneg (by positivity) _ _))
  have p := r.trans (mul_le_mul_of_nonneg_right (by rw [z];linarith :
    (↑(2*m-q):ℝ)+1 ≤ 4*m) (coin_nonneg v _ _))
  exact (one_le_mul_of_one_le_of_one_le s p).trans_eq (by ring)

public lemma raw_lower (h : x ∈ Ioo 0 1) (t : 0 < q)
    (a : (↑(q+r):ℝ) ≤ (q:ℝ)/x) (b : (q:ℝ)/x < ↑(q+r)+1) :
    slope x ^ q ≤ (4*(q:ℝ)/x)^4 * raw q r (location x) := by
  let m := q+r
  have y : q ≤ m := Nat.le_add_right _ _
  have i := max_pair h t a b y
  have u : (q:ℝ) ≤ m := by exact_mod_cast y
  have j : (1:ℝ) ≤ q := by exact_mod_cast t
  have d : (1:ℝ) ≤ (q:ℝ)*m := one_le_mul_of_one_le_of_one_le j (j.trans u)
  have s := slope_pos h
  have l := le_mul_of_one_le_left (by positivity : 0 ≤ slope x^q)
    (one_le_mul_of_one_le_of_one_le d i)
  refine l.trans ?_
  refine le_trans (le_of_eq ?_) ((le_of_eq (congrArg (fun z : ℝ ↦ (4*(m:ℝ))^2*z)
    (identity h t r).symm)).trans ?_)
  · ring
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (raw_nonneg _ _ (location_pos h).le)
  have e : (2*m+q:ℝ)*(2*m-q:ℝ) ≤ (4*m:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  refine (mul_le_mul_of_nonneg_left e (sq_nonneg (4*(m:ℝ)))).trans ?_
  rw [←sq,←pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left a (by norm_num)) 4

end TracePair.Saddle

end
end MandelbrotArea.Periods.RadialSum
