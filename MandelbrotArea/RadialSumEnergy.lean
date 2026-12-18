module

public import MandelbrotArea.RadialSumAnalyticGram
public import MandelbrotArea.RadialSumMoments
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
/-!
# A global bound on every pair of derivative coefficients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open Lauricella

public lemma modes_link (U : ↑components) (i : ℕ) :
    modes U i = (i+1:ℂ)*coefficient (central U) (i+1) := by
  have e : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (restrict U hz).symm)
  rw [modes,taylor,coefficient,e.iteratedDeriv_eq,iteratedDeriv_succ',
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have a : (i+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have b : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  field_simp

public lemma modes_term (U : ↑components) (i : ℕ) :
    centerTerm (central U) (i+1) = π * ‖modes U i‖^2 / (i+1:ℝ) := by
  rw [centerTerm,modes_link,norm_mul,show ‖(i+1:ℂ)‖=(i+1:ℝ) by
    simpa using Complex.norm_natCast (i+1),Nat.cast_add,Nat.cast_one]
  field_simp

public lemma modes_bound (U : ↑components) (i : ℕ) :
    π * ‖modes U i‖^2 ≤ (i+1:ℝ)*volume.real U.val := by
  have b := (Collar.area_sum U).summable.le_tsum (i+1)
    (fun j _ ↦ by unfold centerTerm; positivity)
  rwa [(Collar.area_sum U).tsum_eq,modes_term,div_le_iff₀ (by positivity),mul_comm _ (i+1:ℝ)] at b

@[expose] public def product (U : ↑components) (i j : ℕ) :=
  π * (modes U i * conj (modes U j)).re

public lemma product_bound (U : ↑components) (i j : ℕ) :
    π * (‖modes U i‖ * ‖modes U j‖) ≤ ((i:ℝ)+(j:ℝ)+2)/2 * volume.real U.val := by
  have t := mul_nonneg Real.pi_pos.le (sq_nonneg (‖modes U i‖-‖modes U j‖))
  linarith only [t,modes_bound U i,modes_bound U j]

public lemma product_small (U : ↑components) (i j : ℕ) :
    ‖product U i j‖ ≤ ((i:ℝ)+(j:ℝ)+2)/2 * volume.real U.val := by
  rw [product,norm_mul,Real.norm_of_nonneg Real.pi_pos.le,Real.norm_eq_abs]
  refine le_trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) Real.pi_pos.le) ?_
  rw [norm_mul,Complex.norm_conj]
  exact product_bound U i j

public theorem products (i j : ℕ) : Summable (fun U ↦ product U i j) :=
  Summable.of_norm_bounded
    (component_total.summable.mul_left (((i:ℝ)+(j:ℝ)+2)/2)) fun U ↦ product_small U i j

/-- Every direct satellite of a period-two chart contributes its angle
weight times π/16, using Quiet Replication's period-two theorem. -/
public theorem bulb_tangents (h : period U = 2) :
    HasSum (fun w : Turn ↦ linearArea (target (U,w)) 1) (factor * (π/16)) := by
  refine (weights.mul_right (π/16)).congr_fun ?_
  intro w
  have d : HasDerivAt (fun z : ℂ ↦ -1+z/4) (1/4) w.val := by
    refine ((hasDerivAt_const _ (-1:ℂ)).add ((hasDerivAt_id' w.val).div_const 4)).congr_deriv ?_
    ring
  rw [transport,linearArea,(period_two h (unit_norm w)).deriv_eq,d.deriv]
  congr 1
  norm_num
  ring

end Affine

end
end MandelbrotArea.Periods.RadialSum
