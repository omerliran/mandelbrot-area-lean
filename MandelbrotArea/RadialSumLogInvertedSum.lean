module

public import MandelbrotArea.RadialSumLogInvertedMotion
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
# Absolute summation of every negative Laurent power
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

namespace Post.Inverted

open scoped Classical

@[expose] public def term (m : ℕ) (z : ℂ) (U : ↑components) (n : ℕ) :=
  coeff (move m U) n * z^n

public theorem grid_sum (m : ℕ) (z : ℂ) (n : ℕ) :
    HasSum (fun U ↦ term m z U n) (total m n * z^n) := by
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _) (s:=grid n)
    (f:=fun U ↦ term m z U n) (fun _ b ↦ by rw [term,outside _ b,zero_mul]) using 1
  rw [grid,total,Finset.sum_biUnion (separate_grid _),Finset.sum_mul]
  refine Finset.sum_congr rfl fun p d ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun U b ↦ ?_
  have e : U ∈ grid n := Finset.mem_biUnion.mpr ⟨p,d,b⟩
  rw [term,move_coeff,ite_eq_left e,Collar.mem_block.mp b]

public lemma norm_sum (m : ℕ) (z : ℂ) (n : ℕ) :
    HasSum (fun U ↦ ‖term m z U n‖) (∑ U ∈ grid n, ‖term m z U n‖) :=
  hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (fun _ b ↦ by rw [term,outside _ b,zero_mul,norm_zero])

public theorem majorant (m : ℕ) (z : ℂ) (n : ℕ) :
    (∑' U, ‖term m z U n‖) ≤ 4^(m+2)*(8*‖z‖)^n := by
  rw [(norm_sum m z n).tsum_eq]
  have t (U : ↑components) : ‖term m z U n‖ ≤ 4^(n+m+2)*‖z‖^n := by
    rw [term,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (bound m U n) (by positivity)
  apply le_trans (Finset.sum_le_sum (fun U _ ↦ t U))
  rw [Finset.sum_const,nsmul_eq_mul]
  have a : ((grid n).card:ℝ) ≤ 2^n := by exact_mod_cast grid_count n
  apply le_trans (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 4^(n+m+2)*‖z‖^n))
  rw [show (8:ℝ) = 2*4 by norm_num,mul_pow,mul_pow,Nat.add_assoc,pow_add]
  exact le_of_eq (by ring)

public theorem double (m : ℕ) (b : ‖z‖ < 1/8) :
    Summable (uncurry (term m z)) := by
  have t : Summable (uncurry (fun n U ↦ term m z U n)) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    exact ⟨fun n ↦ (norm_sum m z n).summable,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (majorant m z) ((summable_geometric_of_lt_one (by positivity : 0 ≤ 8*‖z‖)
          (by linarith)).mul_left (4^(m+2)))⟩
  exact t.prod_symm

@[expose] public def whole (m : ℕ) (z : ℂ) := ∑' U, move m U z

public theorem absolute (m : ℕ) (b : z ∈ zone) :
    HasSum (fun U ↦ move m U z) (whole m z) :=
  ((double m (convergence b)).prod.congr fun U ↦ (local_sum m U b).tsum_eq).hasSum

public theorem by_degree (m : ℕ) (b : z ∈ zone) :
    HasSum (fun n ↦ total m n * z^n) (whole m z) := by
  have d := double m (convergence b)
  have e : whole m z = ∑' U, ∑' n, term m z U n :=
    tsum_congr fun U ↦ (local_sum m U b).tsum_eq.symm
  rw [e,← d.tsum_comm]
  exact d.prod_symm.prod.hasSum.congr_fun fun n ↦ (grid_sum m z n).tsum_eq.symm

end Post.Inverted

end LogMean

end
end MandelbrotArea.Periods.RadialSum
