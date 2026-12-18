module

public import MandelbrotArea.RadialSumLogVieta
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
# Uniform first-order expansion of the inverse multiplier over exact periodic points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

@[expose] public def punctured (p : ℕ) : Filter (Circle p) := comap coord (𝓝[≠] 0)

public lemma punctured_le (p : ℕ) : punctured p ≤ near p := comap_mono nhdsWithin_le_nhds

public lemma punctured_ne (p : ℕ) : ∀ᶠ x : Circle p in punctured p, coord x ≠ 0 :=
  (show Tendsto (coord (p:=p)) (punctured p) (𝓝[≠] (0:ℂ)) from
    tendsto_comap).eventually self_mem_nhdsWithin

@[expose] public def factor (x : Circle p) (i : ℕ) :=
  (2:ℂ)^i / (mulAt (coord x) (origin x) i * origin x / track x i)

public lemma factor_tends (t : 1 < p) (i : ℕ) :
    Tendsto (fun x : Circle p ↦ factor x i) (punctured p) (𝓝 1) := by
  have u : (2:ℂ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  have l := (tendsto_const_nhds (x:=(2:ℂ)^i)).div ((ratio t i).mono_left (punctured_le p)) u
  rw [div_self u] at l
  exact l

public lemma factor_step (t : 1 < p) (i : ℕ) :
    ∀ᶠ x : Circle p in punctured p,
      factor x (i+1) * (1 - coord x / track x (i+1)) = factor x i := by
  have e := (ratio t i).eventually_ne (pow_ne_zero _ (by norm_num))
  filter_upwards [e.filter_mono (punctured_le p),
    (track_ne t (i+1)).filter_mono (punctured_le p)] with x h b
  obtain ⟨a,d⟩ := div_ne_zero_iff.mp h
  obtain ⟨m,y⟩ := mul_ne_zero_iff.mp a
  have l : track x (i+1) = track x i ^ 2 + coord x := point_step _ _ _
  rw [factor,factor,mulAt_step,show point (coord x) (origin x) i = track x i by rfl]
  field_simp
  rw [l]
  ring

public lemma first_error (t : 1 < p) (i : ℕ) :
    Tendsto (fun x : Circle p ↦ (factor x (i+1) - 1)/track x (i+1))
      (punctured p) (𝓝 0) := by
  have d := ((factor_tends t (i+1)).sub_const 1).norm.mul_const 3
  rw [sub_self,norm_zero,zero_mul] at d
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [(stable t).filter_mono (punctured_le p)] with x h
  have e := h (i+1)
  rw [norm_div,div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (factor x (i+1)-1)]

public theorem first_expansion (t : 1 < p) (i : ℕ) :
    Tendsto (fun x : Circle p ↦ (factor x i - 1) / coord x -
      ∑ j ∈ Finset.range i, (track x (j+1))⁻¹) (punctured p) (𝓝 0) := by
  induction i with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(track_ne t 0).filter_mono (punctured_le p)] with x h
    change 0 = (2^0/(1*track x 0/track x 0)-1) / coord x - _
    simp [div_self h]
  | succ i ih =>
    have e := ih.add (first_error t i)
    rw [zero_add] at e
    refine e.congr' ?_
    filter_upwards [factor_step t i,punctured_ne p] with x h v
    rw [Finset.sum_range_succ,← h]
    field_simp
    ring

end LogMean

end
end MandelbrotArea.Periods.RadialSum
