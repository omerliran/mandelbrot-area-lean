module

public import MandelbrotArea.RadialSumCompareFar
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
# The positive majorant and its relation to the hypergeometric model
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def piece (q : ℕ) (b : ℂ) (r : ℕ) := Hyper.coefficient q r * ‖b‖^r
@[expose] public def mass (q : ℕ) (b : ℂ) := ∑' r, piece q b r

public lemma piece_nonneg (t : 0 < q) (b : ℂ) (r : ℕ) : 0 ≤ piece q b r :=
  mul_nonneg (Hyper.coefficient_pos t r).le (pow_nonneg (norm_nonneg _) _)

public lemma mass_sum (t : 0 < q) (e : 16 * ‖b‖ < 1) : Summable (piece q b) := by
  have y := (summable_geometric_of_lt_one (by positivity) e).mul_left ((16:ℝ)^q)
  refine Summable.of_nonneg_of_le (piece_nonneg t b) (fun r ↦ ?_) y
  rw [piece,mul_pow,←mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_right (coarse t r) (by positivity)

public lemma mass_one (t : 0 < q) (e : 16 * ‖b‖ < 1) : 1 ≤ mass q b := by
  have y := (mass_sum t e).le_tsum 0 (fun i _ ↦ piece_nonneg t b i)
  simpa only [mass,piece,Hyper.coefficient_zero t,pow_zero,mul_one] using y

public lemma mass_eq (t : 0 < q) (b : ℂ) :
    (mass q b:ℂ) = Hyper.model q (‖b‖:ℂ) := by
  rw [mass,Complex.ofReal_tsum,Hyper.representation t]
  exact tsum_congr fun r ↦ by rw [piece,Complex.ofReal_mul,Complex.ofReal_pow]

public lemma mass_norm (t : 0 < q) (e : 16 * ‖b‖ < 1) :
    ‖Hyper.model q (‖b‖:ℂ)‖ = mass q b := by
  rw [←mass_eq t,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (mass_one t e))]

public lemma model_sum (t : 0 < q) (e : 16 * ‖b‖ < 1) :
    HasSum (fun r ↦ (Hyper.coefficient q r:ℂ) * b^r) (Hyper.model q b) := by
  rw [Hyper.representation t]
  apply Summable.hasSum
  refine Summable.of_norm_bounded (mass_sum t e) fun r ↦ le_of_eq ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg
    (Hyper.coefficient_pos t r).le,piece]

public lemma gap_sum (t : q.Prime) (e : ‖b‖ ≤ domain q) :
    HasSum (fun r ↦ Hyper.gap q r * b^r)
      (Inner.core q b - (Rotation.weight q:ℂ)*Hyper.model q b) := by
  have h := ((Disk.shifted_sum t (inside t.pos e)).mul_left
    ((π:ℂ)/60 * (q:ℂ)^3)).div_const (Forward.choose q:ℂ)
  have g := (model_sum t.pos (radius_bound t.pos e)).mul_left (Rotation.weight q:ℂ)
  refine (h.sub g).congr_fun fun _ ↦ ?_
  rw [Hyper.gap,Hyper.actual,Hyper.target]
  ring

@[expose] public def bill (r : ℕ) := (price+1)*(1/(r:ℝ)^5)
@[expose] public def tail (q r : ℕ) := if q ≤ r then bill r else 0

public lemma bill_nonneg (r : ℕ) : 0 ≤ bill r := by
  rw [bill];have := price_pos;positivity

public lemma tail_nonneg (q r : ℕ) : 0 ≤ tail q r := by
  rw [tail];split
  · exact bill_nonneg _
  exact le_rfl

public lemma tail_le (q r : ℕ) : tail q r ≤ bill r := by
  rw [tail];split
  · exact le_rfl
  exact bill_nonneg _

public lemma bill_sum : Summable bill :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5)).mul_left (price+1)

public lemma tail_sum (q : ℕ) : Summable (tail q) :=
  Summable.of_nonneg_of_le (tail_nonneg q) (tail_le q) bill_sum

public theorem tail_limit : Tendsto (fun q ↦ ∑' r, tail q r) atTop (𝓝 0) := by
  have y (r : ℕ) : Tendsto (fun q ↦ tail q r) atTop (𝓝 (0:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop r] with q e
    exact (ite_eq_right e.not_ge).symm
  have b := tendsto_tsum_of_dominated_convergence bill_sum y
    (Eventually.of_forall fun q r ↦ by rw [Real.norm_of_nonneg (tail_nonneg q r)];exact tail_le _ _)
  rwa [tsum_zero] at b

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
