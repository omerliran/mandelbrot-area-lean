module

public import MandelbrotArea.RadialSumLogPotentialLacunary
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
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Summability of the exterior potential series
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

namespace Post.Potential

open scoped Classical

@[expose] public def term (z w : ℂ) (U : ↑components) (n : ℕ) :=
  coeff (move z U) n * w^n

public lemma outside (h : legal z) (w : ℂ) (b : U ∉ grid n) : term z w U n = 0 := by
  rw [term,move_coeff h,ite_eq_right b,zero_mul]

public theorem grid_sum (h : legal z) (w : ℂ) (n : ℕ) :
    HasSum (fun U ↦ term z w U n) (sumAt z n * w^n) := by
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _) (s:=grid n)
    (f:=fun U ↦ term z w U n) (fun _ b ↦ outside h _ b) using 1
  rw [grid,sumAt,Finset.sum_biUnion (separate_grid _),Finset.sum_mul]
  refine Finset.sum_congr rfl fun p d ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun U b ↦ ?_
  have e : U ∈ grid n := Finset.mem_biUnion.mpr ⟨p,d,b⟩
  rw [term,move_coeff h,ite_eq_left e,Collar.mem_block.mp b]

public lemma norm_sum (h : legal z) (w : ℂ) (n : ℕ) :
    HasSum (fun U ↦ ‖term z w U n‖) (∑ U ∈ grid n, ‖term z w U n‖) :=
  hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (fun _ b ↦ by rw [outside h _ b,norm_zero])

public theorem majorant (h : legal z) (l : 2 ≤ ‖z‖) (w : ℂ) (n : ℕ) :
    (∑' U, ‖term z w U n‖) ≤ (64*‖w‖)^n := by
  rw [(norm_sum h w n).tsum_eq]
  have t (U : ↑components) : ‖term z w U n‖ ≤ 32^n*‖w‖^n := by
    rw [term,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (move_coeff_bound h l U n) (by positivity)
  apply le_trans (Finset.sum_le_sum (fun U _ ↦ t U))
  rw [Finset.sum_const,nsmul_eq_mul]
  have a : ((grid n).card:ℝ) ≤ 2^n := by exact_mod_cast grid_count n
  apply le_trans (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 32^n*‖w‖^n))
  rw [← mul_assoc,← mul_pow,← mul_pow,show (2:ℝ)*32 = 64 by norm_num]

public theorem double (h : legal z) (l : 2 ≤ ‖z‖) (b : ‖w‖ < 1/64) :
    Summable (uncurry (term z w)) := by
  have t : Summable (uncurry (fun n U ↦ term z w U n)) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    exact ⟨fun n ↦ (norm_sum h w n).summable,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (majorant h l w) (summable_geometric_of_lt_one (by positivity : 0 ≤ 64*‖w‖)
          (by linarith))⟩
  exact t.prod_symm

public theorem single (h : legal z) (l : 2 ≤ ‖z‖) (b : ‖w‖ < 1/64) (U : ↑components) :
    HasSum (term z w U) (move z U w) := by
  have a : w ∈ zone := mem_ball_zero_iff.mpr (by linarith : ‖w‖ < 1/16)
  refine (Complex.hasSum_taylorSeries_on_ball (move_analytic h l U).differentiableOn a).congr_fun
    (fun i ↦ ?_)
  simp only [term,coeff,sub_zero,smul_eq_mul]
  ring

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
