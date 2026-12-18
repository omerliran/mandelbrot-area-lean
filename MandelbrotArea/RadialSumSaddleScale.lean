module

public import MandelbrotArea.RadialSumSaddleCoin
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
# The rational critical point and its algebraic exponential factor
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

@[expose] public def location (x : ℝ) := (1+x)*(1-x)/((2+x)^2 * (2-x)^2)
@[expose] public def slope (x : ℝ) := (2+x)*(1-x)/((2-x)*(1+x))

public lemma location_pos (h : x ∈ Ioo 0 1) : 0 < location x := by
  have := h.1
  have : 0 < 2-x := by linarith [h.2]
  have : 0 < 1-x := sub_pos.mpr h.2
  rw [location]
  positivity

public lemma slope_pos (h : x ∈ Ioo 0 1) : 0 < slope x := by
  have := h.1
  have : 0 < 2-x := by linarith [h.2]
  have : 0 < 1-x := sub_pos.mpr h.2
  rw [slope]
  positivity

public lemma location_lt (h : x ∈ Ioo 0 1) : location x < 1/16 := by
  have := h.1
  have : 0 < 2-x := by linarith [h.2]
  rw [location,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [show 0 < x^2 by positivity,show 0 < x^4 by positivity]

public lemma coin_pair (h : x ∈ Ioo 0 1) (y : q ≤ m) :
    slope x ^ q * coin (1+x) (2*m+q) m * coin (1-x) (2*m-q) m =
      rise m q * Disk.stair m q * location x ^ m := by
  have a : 0 < 1-x := sub_pos.mpr h.2
  have b : 0 < 2-x := by linarith
  have c := h.1
  rw [slope,coin,coin,location,rise,Disk.stair,
    show 2*m+q-m=m+q by omega,show 2*m-q-m=m-q by omega,
    show 1+(1+x)=2+x by ring,show 1+(1-x)=2-x by ring,
    pow_add (1+x),pow_add (2+x),pow_sub₀ (1-x) a.ne' y,
    pow_sub₀ (2-x) b.ne' (by omega : q ≤ 2*m)]
  simp only [div_pow,mul_pow,pow_mul]
  field_simp

@[expose] public def raw (q r : ℕ) (z : ℝ) :=
  (q:ℝ)/↑(q+r) * (Band.A q r * Band.D q r) * z^(q+r)

public lemma raw_nonneg (q r : ℕ) (h : 0 ≤ x) : 0 ≤ raw q r x := by
  have := Band.A_pos q r
  have := Band.D_pos q r
  rw [raw]
  positivity

public theorem identity (h : x ∈ Ioo 0 1) (t : 0 < q) (r : ℕ) :
    (2*↑(q+r)+q:ℝ)*(2*↑(q+r)-q:ℝ)*raw q r (location x) =
      (q:ℝ)*↑(q+r)*(slope x ^ q *
        coin (1+x) (2*(q+r)+q) (q+r)*coin (1-x) (2*(q+r)-q) (q+r)) := by
  rw [coin_pair h (Nat.le_add_right _ _),raw,← main_fixed]
  have y := congrArg₂ (fun a b : ℝ ↦ a*b)
    (fixed_exact t r) (main_exact t r)
  have a : (↑(q+r):ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination -location x ^ (q+r) * y

end TracePair.Saddle

end
end MandelbrotArea.Periods.RadialSum
