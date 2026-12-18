module

public import MandelbrotArea.RadialSumJumpLog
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
# The complete reciprocal-logarithm value and the ordinary logarithmic target
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Jump

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ}

@[expose] public def signal (q : ℕ) (f : ℂ → ℂ) : ℝ :=
  30 / π^3 * (q:ℝ)^2 * ∑' n, (channelAt q n f).im

public theorem signal_eq (l : IsJump f g jump) (t : q.Prime) :
    (signal q f:ℂ) = Deform.test q g := by
  have u : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [signal,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_tsum]
  simp only [channel_eq l t,tsum_mul_left]
  rw [Deform.test]
  push_cast
  field_simp

public theorem signal_summable (l : IsJump f g jump) (t : q.Prime)
    (b : Summable fun n ↦ channelAt q n g) :
    Summable fun n ↦ (channelAt q n f).im := by
  have d := (b.hasSum.mul_left (π:ℂ)).congr_fun (channel_eq l t)
  simpa using (Complex.hasSum_re d).summable

public theorem log_summable (t : q.Prime) : Summable fun n ↦ (channelAt q n logarithm).im := by
  have y := radius_inside t.pos
  have w := (primitive t.pos).norm'_eq_one t.ne_zero
  have d : HasSum (fun n ↦ channelAt q n axis)
      ((π:ℂ)^2/15 * Deform.amplitude (rotor q) (scaleAt q)) := by
    refine (axis_evaluation y w).congr_fun fun n ↦ ?_
    simp only [channelAt,axis_moment n y w,(primitive t.pos).pow_eq_one_iff_dvd]
  exact signal_summable probe t d.summable

public theorem log_over_summable (t : q.Prime) : Summable fun n ↦ (channelAt q n logOver).im :=
  signal_summable reciprocal t (selected t).summable

public theorem log_over_exact (t : q.Prime) : signal q logOver = -2*π := by
  apply Complex.ofReal_injective
  rw [signal_eq reciprocal t,exact_jump t]
  push_cast
  rfl

public theorem ordinary_limit :
    Tendsto (fun n ↦ (signal (Deform.prime n) logarithm:ℂ)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) :=
  axis_limit.congr' (Eventually.of_forall fun n ↦ (signal_eq probe (is_prime n)).symm)

public theorem ordinary_total :
    HasSum (fun n ↦ (Deform.moment n logarithm 1 1).im)
      (π^3/15 * volume.real Periods.attracting) := by
  have h := real_axis one
  rw [argument_one,norm_one,one_pow,Complex.ofReal_one,total_one] at h
  have a := (h.mul_left (π:ℂ)).congr_fun (fun n ↦ imaginary probe n one (map_one _))
  apply Complex.hasSum_ofReal.mp
  push_cast
  convert a using 1
  ring

public theorem log_over_total :
    HasSum (fun n ↦ (Deform.moment n logOver 1 1).im) (π^4/15) := by
  have a := ((marked_sum one).mul_left (π:ℂ)).congr_fun
    (fun n ↦ imaginary reciprocal n one (map_one _))
  apply Complex.hasSum_ofReal.mp
  push_cast
  convert a using 1
  ring

end TracePair.Jump

end
end MandelbrotArea.Periods.RadialSum
