module

public import MandelbrotArea.RadialSumCutRows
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
# Disjoint decomposition of the attracting area in each centered disk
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

@[expose] public def profile (r : ℝ) := volume.real (ball (0:ℂ) r ∩ attracting)

public lemma finite (U : ↑components) : volume U.val ≠ ⊤ :=
  measure_ne_top_of_subset (component_sub U) Interior.finite_M

public lemma clipped_nonneg (p : ℕ) (a : ℂ) (r : ℝ) : 0 ≤ clipped p a r :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

public lemma clipped_bound (p : ℕ) (t : Inside a) (r : ℝ) :
    clipped p a r ≤ area p := by
  rw [clipped,Collar.area_block]
  exact Finset.sum_le_sum fun U _ ↦
    measureReal_mono (inter_subset_right.trans (domain_sub U t)) (finite U)

public lemma clipped_zero (a : ℂ) (r : ℝ) : clipped 0 a r = 0 := by
  have h : Collar.block 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    exact fun U e ↦ (period_pos U).ne' (Collar.mem_block.mp e)
  simp [clipped,h]

public theorem components_sum (r : ℝ) :
    HasSum (fun U : ↑components ↦ sectionArea U 1 r) (profile r) := by
  let D := fun U : ↑components ↦ ball (0:ℂ) r ∩ U.val
  have d : Pairwise (Function.onFun Disjoint D) :=
    fun U V h ↦ Disjoint.mono inter_subset_right inter_subset_right
      (components_disjoint U.property V.property (fun e ↦ h (Subtype.ext e)))
  have e : (∑' U, volume (D U)) = volume (ball (0:ℂ) r ∩ attracting) := by
    rw [← measure_iUnion d (fun U ↦ measurableSet_ball.inter
      (component_open U.property).measurableSet)]
    simp only [D,←inter_iUnion,components_cover]
  have b := ENNReal.summable_toReal (f:=fun U ↦ volume (D U))
    (e.symm ▸ measure_ne_top_of_subset (inter_subset_right.trans all_subset) Interior.finite_M)
  have c := congrArg ENNReal.toReal e
  rw [ENNReal.tsum_toReal_eq (fun U ↦ measure_ne_top_of_subset inter_subset_right (finite U))] at c
  simp only [sectionArea,domain_one]
  exact b.hasSum_iff.mpr c

public theorem profile_sum (r : ℝ) :
    HasSum (fun p ↦ clipped p 1 r) (profile r) := by
  refine ((components_sum r).tsum_fiberwise period).congr_fun fun p ↦ ?_
  let D := period ⁻¹' {p}
  rw [tsum_subtype D (fun U ↦ sectionArea U 1 r),tsum_eq_sum (s:=Collar.block p)]
  · exact Finset.sum_congr rfl fun U e ↦
      (Set.indicator_of_mem (s:=D) (Collar.mem_block.mp e) (fun V ↦ sectionArea V 1 r)).symm
  exact fun U e ↦ Set.indicator_of_notMem (s:=D) (mt Collar.mem_block.mpr e) _

public theorem exhausted {E : Set ℂ} (t : E ⊆ MandelbrotArea.M) (h : 2 ≤ r) :
    volume.real (ball (0:ℂ) r ∩ E) = volume.real E := by
  apply measureReal_congr
  have l : ∀ᵐ z : ℂ ∂volume, z ∉ Metric.sphere (0:ℂ) r :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere (volume : Measure ℂ) 0 r)
  filter_upwards [l] with z d
  apply propext
  refine ⟨fun e ↦ e.2,fun e ↦ ⟨mem_ball_zero_iff.mpr ?_,e⟩⟩
  exact lt_of_le_of_ne ((critical_bound (t e) 0).trans h) (mt mem_sphere_zero_iff_norm.mpr d)

public theorem profile_end (h : 2 ≤ r) : profile r = volume.real attracting :=
  exhausted all_subset h

public lemma lost_area (U : ↑components) (t : Inside a) (r : ℝ) :
    sectionArea U 1 r - sectionArea U a r =
      volume.real (ball (0:ℂ) r ∩ (U.val \ domain U a)) := by
  rw [sectionArea,domain_one,sectionArea,inter_sdiff_distrib_left,
    measureReal_sdiff (inter_subset_inter_right _ (domain_sub U t))
      (measurableSet_ball.inter (domain_measurable U t))
      (measure_ne_top_of_subset inter_subset_right (finite U))]

public theorem clipped_loss (p : ℕ) (t : Inside a) (r : ℝ) :
    clipped p 1 r - clipped p a r =
      ∑ U ∈ Collar.block p, volume.real (ball (0:ℂ) r ∩ (U.val \ domain U a)) := by
  simp only [clipped,←Finset.sum_sub_distrib, lost_area _ t]

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
