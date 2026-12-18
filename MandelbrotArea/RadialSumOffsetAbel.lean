module

public import MandelbrotArea.RadialSumOffsetJoint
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
# The two boundary values through monotone convergence
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

@[expose] public def scale (x : ℝ) := x*(1-x)

public lemma abel {s : ℕ → ℝ} {F : ℝ → ℝ} (t : 0 ≤ s) (h : ContinuousAt F (1/2))
    (e : ∀ x : ℝ, 0 < x → x < 1/2 → HasSum (fun n ↦ s n * scale x ^ n) (F x)) :
    HasSum (fun n ↦ s n * scale (1/2)^n) (F (1/2)) := by
  let l := 𝓝[<] (1/2:ℝ)
  have b : ∀ᶠ x in l, 0 < x ∧ x < 1/2 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num))).and self_mem_nhdsWithin
  have d : Tendsto F l (𝓝 (F (1/2))) := h.tendsto.mono_left nhdsWithin_le_nhds
  have u : Tendsto scale l (𝓝 (scale (1/2))) :=
    ((show Continuous scale by unfold scale; fun_prop).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have a : ∀ S : Finset ℕ, ∑ i ∈ S, s i * scale (1/2)^i ≤ F (1/2) := by
    intro S
    refine le_of_tendsto_of_tendsto
      (tendsto_finsetSum S (f:=fun i x ↦ s i * scale x^i)
        (fun i _ ↦ (u.pow i).const_mul _)) d ?_
    filter_upwards [b] with x w
    have v : 0 < scale x := mul_pos w.1 (by linarith [w.2])
    have r := e x w.1 w.2
    exact (r.summable.sum_le_tsum S (fun i _ ↦ mul_nonneg (t i) (pow_nonneg v.le _))).trans_eq
      r.tsum_eq
  have v : 0 < scale (1/2) := by norm_num [scale]
  have r := summable_of_sum_le (f:=fun n ↦ s n * scale (1/2)^n)
    (fun i ↦ mul_nonneg (t i) (pow_nonneg v.le _)) a
  suffices ∑' n, s n * scale (1/2)^n = F (1/2) by rw [← this]; exact r.hasSum
  refine le_antisymm (r.tsum_le_of_sum_le a) (le_of_tendsto d ?_)
  filter_upwards [b] with x w
  have c : 0 < scale x := mul_pos w.1 (by linarith [w.2])
  have i : scale x ≤ scale (1/2) := by unfold scale; nlinarith [sq_nonneg (x-1/2)]
  have y := e x w.1 w.2
  exact y.tsum_eq.symm.trans_le (y.summable.tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.le i _) (t j)) r)

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
