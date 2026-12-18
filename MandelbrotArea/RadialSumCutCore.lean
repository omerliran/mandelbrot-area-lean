module

public import MandelbrotArea.RadialSumCutUniform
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
# Exact inner disk, annular increments and the unweighted endpoint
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

public theorem main_ball : ball (0:ℂ) (1/4) ⊆ Affine.first.val := by
  intro z d
  have a : ‖4*z‖ < 1 := by
    rw [norm_mul,Complex.norm_ofNat]
    linarith [mem_ball_zero_iff.mp d]
  have b : 1 ≤ ‖Endpoint.J (4*z)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Endpoint.J,Complex.add_re,Complex.one_re]
    exact le_add_of_nonneg_right (Endpoint.root_re _)
  have l : ‖Endpoint.W (4*z)‖ < 1 := by
    have y := le_mul_of_one_le_right (norm_nonneg (Endpoint.W (4*z))) b
    rw [← norm_mul,Endpoint.branch] at y
    exact y.trans_lt a
  rw [← domain_one]
  refine ⟨_,mem_ball_zero_iff.mpr l,?_⟩
  rw [chart,one_mul,main_value Affine.first_period l.le]
  have h : 2 - Endpoint.W (4*z) = Endpoint.J (4*z) := by rw [Endpoint.W,Endpoint.J];ring
  rw [h,Endpoint.branch]
  ring

public theorem profile_start (h : 0 ≤ r) (v : r ≤ 1/4) :
    profile r = π*r^2 := by
  have b : Affine.first.val ⊆ attracting := by
    rw [← components_cover]
    exact subset_iUnion (fun U : ↑components ↦ U.val) Affine.first
  rw [profile,inter_eq_left.mpr ((ball_subset_ball v).trans (main_ball.trans b)),ball_real h]

public theorem inner_limit (h : 0 ≤ r) (v : r ≤ 1/4) :
    Tendsto (fun n ↦ Jump.signal (Deform.prime n) (kernelLog r))
      atTop (𝓝 (-2 * π * r^2)) := by
  rw [mul_assoc,←profile_start h v]
  exact uniform.tendsto_at h

public theorem outer_limit (h : 2 ≤ r) :
    Tendsto (fun n ↦ (Jump.signal (Deform.prime n) (kernelLog r):ℂ))
      atTop (𝓝 (∑' w : {z : ℂ | ‖z‖=1}, scaledRadial w)) :=
  Jump.ordinary_limit.congr' (Eventually.of_forall fun n ↦ by
    simp only [signal_end (is_prime n) h])

public theorem profile_increment (h : 0 ≤ r) (d : r ≤ s) :
    profile s - profile r ∈ Icc 0 (π*(s^2-r^2)) := by
  have y : (volume : Measure ℂ) (ball 0 s) ≠ ⊤ := by finiteness
  rw [profile,profile,←measureReal_sdiff (inter_subset_inter_left _ (ball_subset_ball d))
    (measurableSet_ball.inter attracting_open.measurableSet)
    (measure_ne_top_of_subset inter_subset_left y),mul_sub,
    ←ball_real (h.trans d),←ball_real h,
    ←measureReal_sdiff (ball_subset_ball d) measurableSet_ball y]
  refine ⟨measureReal_nonneg,measureReal_mono ?_ (measure_ne_top_of_subset sdiff_subset y)⟩
  exact fun z e ↦ ⟨e.1.1,fun l ↦ e.2 ⟨l,e.1.2⟩⟩

public theorem increment (t : q.Prime) (h : 0 ≤ r) (d : r ≤ s) :
    Jump.signal q (kernelLog r) + 2 * π * r^2 ≤
      Jump.signal q (kernelLog s) + 2 * π * s^2 := by
  have l := error_mono t h d
  rw [error,error] at l
  linarith [(profile_increment h d).2]

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
