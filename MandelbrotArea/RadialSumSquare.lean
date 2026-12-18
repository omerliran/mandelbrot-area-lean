module

public import MandelbrotArea.RadialSumComparison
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
# A coercive estimate over finite squares of orders
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open scoped Classical

public lemma plane_modes (U : ↑components) (I : Finset ℕ) :
    (∑ t ∈ I ×ˢ I, cost t U) ≤ 2*∑ t ∈ I ×ˢ I, ‖entry t U‖ := by
  by_cases h : U = first
  · simp [entry,cost,h]
  rw [Finset.sum_product,Finset.sum_product]
  simp only [entry,cost,ite_eq_right h,product,norm_mul,Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_eq_abs]
  simp_rw [← Finset.mul_sum _ _ π]
  have e := mul_le_mul_of_nonneg_left (plane_bound (modes U) I) Real.pi_pos.le
  rw [pow_two,Finset.sum_mul_sum] at e
  linarith only [e]

public theorem raw_square (I : Finset ℕ) :
    (∑ t ∈ I ×ˢ I, raw t) ≤ 2*∑ t ∈ I ×ˢ I, projected t := by
  have a : HasSum (fun U ↦ ∑ t ∈ I ×ˢ I, cost t U) (∑ t ∈ I ×ˢ I, raw t) :=
    hasSum_sum fun t _ ↦ (costs t).hasSum
  have b : HasSum (fun U ↦ ∑ t ∈ I ×ˢ I, ‖entry t U‖) (∑ t ∈ I ×ˢ I, projected t) :=
    hasSum_sum fun t _ ↦ (entries t).summable.norm.hasSum
  exact hasSum_le (fun U ↦ plane_modes U I) a (b.mul_left 2)

public theorem square_bound (I : Finset ℕ) (s : Summable totalVariation) :
    (∑ t ∈ I ×ˢ I, raw t) ≤
      (4*(∑' t, totalVariation t) + 2*projected (0,0))/(1-4*factor) := by
  rw [le_div_iff₀ (by linarith [factor_quarter])]
  have u := Finset.sum_le_sum (s:=I ×ˢ I) fun t _ ↦ projected_le_variation t
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at u
  have b := s.sum_le_tsum (I ×ˢ I) fun t _ ↦ variation_nonneg t
  have c := hasSum_ite_eq ((0,0):Mode) (projected (0,0))
  have v := c.summable.sum_le_tsum (I ×ˢ I) (fun t _ ↦ by
    split; exact projected_nonneg _; exact le_rfl)
  rw [c.tsum_eq] at v
  linarith only [raw_square I,u,b,v]

public theorem variation_iff : Summable totalVariation ↔ Summable raw := by
  refine ⟨fun s ↦ ?_,fun s ↦ (s.mul_left (1+factor)).of_nonneg_of_le
    variation_nonneg variation_le⟩
  apply summable_of_sum_le raw_nonneg
    (c:=(4*(∑' t, totalVariation t) + 2*projected (0,0))/(1-4*factor))
  intro F
  let I := (F.image Prod.fst) ∪ (F.image Prod.snd)
  have e : F ⊆ I ×ˢ I := by
    intro t h
    exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ h),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg e (fun t _ _ ↦ raw_nonneg t)).trans
    (square_bound I s)

end Affine

end
end MandelbrotArea.Periods.RadialSum
