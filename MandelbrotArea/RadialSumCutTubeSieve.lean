module

public import MandelbrotArea.RadialSumCutTubeMeans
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The integrated jump of the actual truncated resolvents yields the unweighted radial sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace Tube

variable {t h : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X D : α → ℂ}

public theorem moment (t : Inside a) (n : ℕ) :
    Recovers (fun b ↦ Deform.moment n (resolvent b) a 1) 4 (Deform.moment n axis a 1) := by
  simp only [Deform.moment,one_pow]
  refine Recovers.sum n.divisors
    (F:=fun p b ↦ Rotation.coefficient p (n/p) *
      (Deform.kernel p (n/p) (resolvent b) (a^p) 1 -
        Deform.baseline p (resolvent b) (a^p))) (fun p e ↦ ?_)
  have b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
    (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  exact ((kernel p b (t.pow p)).sub (baseline p (t.pow p))).scale _

public theorem channel (t : q.Prime) (n : ℕ) :
    Recovers (fun b ↦ channelAt q n (resolvent b)) 4 (channelAt q n axis) := by
  by_cases d : q ∣ n
  · simp only [channelAt,ite_eq_left d]
    exact moment (radius_inside t.pos) _
  simp only [channelAt,ite_eq_right d]
  exact Recovers.zero _

@[expose] public def partialTransform (q N : ℕ) (b : ℂ) :=
  (30/(π:ℂ)^2) * (q:ℂ)^2 * ∑ n ∈ Finset.range N, channelAt q n (resolvent b)

@[expose] public def totalJump (f : ℂ → ℂ) := limUnder atTop (integral f 4)

public theorem finite (t : q.Prime) (N : ℕ) :
    Recovers (partialTransform q N) 4
      ((30/(π:ℂ)^2) * (q:ℂ)^2 * ∑ n ∈ Finset.range N, channelAt q n axis) :=
  (Recovers.sum (Finset.range N) (F:=fun n b ↦ channelAt q n (resolvent b))
    (fun n _ ↦ channel t n)).scale _

public theorem summable (t : q.Prime) : Summable fun n ↦ channelAt q n axis := by
  have y := radius_inside t.pos
  have w := (primitive t.pos).norm'_eq_one t.ne_zero
  refine ((axis_evaluation y w).congr_fun (g:=fun n ↦ channelAt q n axis) ?_).summable
  intro n
  simp only [channelAt,axis_moment n y w,(primitive t.pos).pow_eq_one_iff_dvd]

public theorem sieve (t : q.Prime) :
    Tendsto (fun N ↦ totalJump (partialTransform q N)) atTop (𝓝 (Deform.test q axis)) := by
  exact ((summable t).hasSum.tendsto_sum_nat.const_mul _).congr' (Eventually.of_forall
    fun N ↦ (finite t N).result.limUnder_eq.symm)

public theorem unweighted :
    Tendsto (fun i ↦ limUnder atTop (fun N ↦
      totalJump (partialTransform (Deform.prime i) N))) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) :=
  axis_limit.congr' (Eventually.of_forall fun i ↦ (sieve (is_prime i)).limUnder_eq.symm)

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
