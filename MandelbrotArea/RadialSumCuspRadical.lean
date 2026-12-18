module

public import MandelbrotArea.RadialSumCuspParametric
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
# The exact elementary square-root coefficient at the first singularity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def gap (q : ℕ) (b : ℝ) := 4*(level q-b)/(amp q)^3
@[expose] public def inversePath (q : ℕ) (b : ℝ) :=
  1 / (1+gap q b+Real.sqrt (gap q b*(2+gap q b)))

public lemma gap_pos (t : 0 < q) (h : x < level q) : 0 < gap q x := by
  have := a_pos t
  have := sub_pos.mpr h
  unfold gap
  positivity

public lemma inverse_inside (t : 0 < q) (h : x < level q) : inversePath q x ∈ Ioo 0 1 := by
  have d := gap_pos t h
  rw [inversePath]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr
    (by linarith [Real.sqrt_nonneg (gap q x * (2+gap q x))])⟩

public lemma back (t : 0 < q) (h : x < level q) :
    path q (inversePath q x) = x := by
  have d := gap_pos t h
  have a := a_pos t
  have e : (1-inversePath q x)^2 = 2 * gap q x * inversePath q x := by
    have r := Real.sq_sqrt (by positivity : 0 ≤ gap q x*(2+gap q x))
    rw [inversePath]
    generalize Real.sqrt (gap q x * (2+gap q x)) = s at r ⊢
    have c : 0 < 1 + gap q x + s := by nlinarith
    field_simp
    linear_combination r
  have u := (inverse_inside t h).1
  rw [path,e,gap]
  field_simp
  ring

public lemma inverse_tendsto (t : 0 < q) :
    Tendsto (inversePath q) (𝓝[<] (level q)) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have e : gap q (level q) = 0 := by simp [gap]
    have b : ContinuousAt (gap q) (level q) := by unfold gap;fun_prop
    have d : ContinuousAt (inversePath q) (level q) := by
      unfold inversePath
      fun_prop (disch:=simp [e])
    simpa [ContinuousWithinAt,inversePath,e] using d.continuousWithinAt (s:=Iio (level q))
  filter_upwards [self_mem_nhdsWithin] with b h
  exact (inverse_inside t h).2

public theorem radical (t : q.Prime) :
    Tendsto (fun b : ℝ ↦ Real.sqrt (level q-b)*(Deform.transform q b).re)
      (𝓝[<] (level q)) (𝓝 (Real.sqrt ((amp q)^3/8)*constant q)) := by
  let G := fun y : ℝ ↦ Real.sqrt ((amp q)^3/(8*y))
  have c : ContinuousAt G 1 := by unfold G;fun_prop (disch:=norm_num)
  have a := (c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))).mul (parametric t)
  rw [show G 1 = Real.sqrt ((amp q)^3/8) by simp [G]] at a
  refine (a.comp (inverse_tendsto t.pos)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b h
  have d := inverse_inside t.pos h
  have y : level q-b = (amp q)^3/(8*inversePath q b) * (1-inversePath q b)^2 := by
    have r := back t.pos h
    rw [path] at r
    linear_combination r
  have := a_pos t.pos
  have := d.1
  simp only [comp_apply,back t.pos h]
  rw [y,Real.sqrt_mul (by positivity),Real.sqrt_sq (sub_nonneg.mpr d.2.le),mul_assoc]

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
