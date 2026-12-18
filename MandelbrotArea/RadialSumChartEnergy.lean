module

public import MandelbrotArea.RadialSumCorrelations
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
# The original charts and the direct children of the main cardioid as Hilbert vectors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

open scoped Classical

@[expose] public def scale (i : ℕ) : ℂ := (Real.sqrt (π/(i+1:ℝ)) : ℂ)

public lemma scale_square (i : ℕ) : ‖scale i‖^2 = π/(i+1:ℝ) := by
  rw [scale,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

@[expose] public def data (p : State) :=
  if p.1 = first then 0 else scale p.2 * modes p.1 p.2

public lemma data_row (U : ↑components) :
    HasSum (fun i ↦ ‖data (U,i)‖^2) (rest U) := by
  by_cases h : U = first
  · simp [data,rest,h]
  have e := (hasSum_nat_add_iff' 1).mpr (Collar.area_sum U)
  rw [Finset.sum_range_one,show centerTerm (central U) 0 = 0 by simp [centerTerm],sub_zero] at e
  rw [rest,ite_eq_right h]
  refine e.congr_fun fun i ↦ ?_
  simp only [data,ite_eq_right h,norm_mul,mul_pow,scale_square,modes_term]
  ring

public theorem data_total :
    HasSum (fun p ↦ ‖data p‖^2) (volume.real attracting - 3*π/8) := by
  have b : Summable (fun p ↦ ‖data p‖^2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    exact ⟨fun U ↦ (data_row U).summable,rest_total.summable.congr
      (fun U ↦ (data_row U).tsum_eq.symm)⟩
  exact b.hasSum_iff.mpr ((b.hasSum.prod_fiberwise data_row).unique rest_total)

@[expose] public def charts : Space := ⟨data,mem_space _ data_total.summable⟩

public theorem charts_norm : ‖charts‖^2 = volume.real attracting - 3*π/8 :=
  (norm_energy charts).unique data_total

@[expose] public def direct (w : Turn) : State := child ((first,0),w)

public lemma direct_injective : Injective direct :=
  fun _ _ h ↦ congrArg Prod.snd (child_injective h)

@[expose] public def tangent (w : Turn) :=
  scale 0 * deriv (extended (target (first,w))) 1

public lemma tangent_area (w : Turn) :
    ‖tangent w‖^2 = linearArea (target (first,w)) 1 := by
  simp [tangent,mul_pow,scale_square,linearArea]

@[expose] public def starts := Function.extend direct tangent (fun _ ↦ 0)

public lemma starts_sum : HasSum (fun p ↦ ‖starts p‖^2) (π*base) := by
  refine (direct_injective.hasSum_iff (f:=fun p ↦ ‖starts p‖^2) ?_).mp
    (first_children.congr_fun ?_)
  · exact fun p e ↦ by simp [starts,Function.extend_apply' _ _ _ e]
  · exact fun w ↦ by rw [comp_apply,starts,direct_injective.extend_apply,tangent_area]

@[expose] public def seed : Space := ⟨starts,mem_space _ starts_sum.summable⟩

public theorem seed_norm : ‖seed‖^2 = π*base := (norm_energy seed).unique starts_sum

public lemma initial_orthogonal : inner ℝ seed (shift charts) = 0 := by
  refine (lp.hasSum_inner (𝕜:=ℝ) seed (shift charts)).unique (hasSum_zero.congr_fun ?_)
  intro p
  change inner ℝ (starts p) (spread data p) = 0
  by_cases h : p ∈ range direct
  · obtain ⟨w,rfl⟩ := h
    simp [direct,spread_edge,data]
  simp [starts,Function.extend_apply' _ _ _ h]

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
