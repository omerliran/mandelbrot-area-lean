module

public import MandelbrotArea.RadialSumLogCommonBinomial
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
# Finite rational means across all periods for a complete set of attachment angles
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

namespace Common

open Gap

open Post.Laurent

@[expose] public def rotationFormula (j q : ℕ) (z : ℂ) :=
  (∑ m ∈ Finset.range (j+2), aggregate j m (q*m) * z^(q*m)) -
    (z/2)^(q*(j+2)) * sectionValue q (z/2) j (q*(j+2)+2*j+1)

public theorem rotation_rational (j q : ℕ) (e : z ∈ Q) :
    rotationFormula j q z ∈ Q := by
  have a := Q.div_mem e q_two
  exact Q.sub_mem (Q.sum_mem fun _ _ ↦ Q.mul_mem (filtered_rational _ _ _) (Q.pow_mem e _))
    (Q.mul_mem (Q.pow_mem a _) (section_rational a _ _ _))

public theorem rotation_tail (j : ℕ) (h : 0 < q) (b : ‖z‖ ≤ 1) :
    HasSum (fun m ↦ aggregate j (m+(j+2)) (q*(m+(j+2))) * z^(q*(m+(j+2))))
      (-((z/2)^(q*(j+2)) * sectionValue q (z/2) j (q*(j+2)+2*j+1))) := by
  have d : ‖z/2‖ < 1 := by rw [norm_div,Complex.norm_ofNat]; linarith
  have s := section_sum h d (show j ≤ q*(j+2)+2*j+1 by omega)
  refine ((s.mul_left ((z/2)^(q*(j+2)))).neg).congr_fun fun m ↦ ?_
  rw [aggregate,powers (dvd_mul_left _ _) (Nat.mul_pos h (by omega)) (by omega),bin,
    show q*m+(q*(j+2)+2*j+1)=q*(m+(j+2))+2*j+1 by ring]
  rw [show q*(m+(j+2))=q*m+q*(j+2) by ring]
  simp only [div_eq_mul_inv,mul_pow,pow_add]
  ring

public theorem rotations (j : ℕ) (h : 0 < q) (b : ‖z‖ ≤ 1) :
    HasSum (fun p ↦ average j p q (z^p)) (rotationFormula j q z) := by
  obtain ⟨a,t⟩ := rotation_response j h b
  have y := ((hasSum_nat_add_iff' (j+2)).mpr t).unique (rotation_tail j h b)
  exact (show (∑' p, average j p q (z^p)) = rotationFormula j q z by
    rw [rotationFormula]
    linear_combination y) ▸ a.hasSum

public theorem endpoints (j : ℕ) (h : 0 < q) :
    HasSum (fun p ↦ average j p q 1) (rotationFormula j q 1) := by
  simpa only [one_pow] using rotations j h (show ‖(1:ℂ)‖ ≤ 1 by simp)

public theorem attachment_rational (j : ℕ) (h : 0 < q) :
    ∃ r : ℚ, HasSum (fun p ↦ average j p q 1) (r:ℂ) := by
  obtain ⟨r,t⟩ := q_iff.mp (rotation_rational j q Q.one_mem)
  exact ⟨r,t.symm ▸ endpoints j h⟩

public theorem reciprocal_average (h : 0 < q) :
    HasSum (fun p ↦ average 0 p q 1) (-1 / ((2:ℂ)^q * (2^q - 1))) := by
  have r : aggregate 0 1 (q*1) = 0 := by simp [aggregate]
  have d : rotationFormula 0 q 1 = -1 / ((2:ℂ)^q * (2^q - 1)) := by
    rw [rotationFormula,show 0+2=2 by rfl,Finset.sum_range_succ,Finset.sum_range_one,Nat.mul_zero,
      empty,zero_mul,r,zero_mul,zero_add,zero_sub,sectionValue,one_div (2:ℂ),pow_mul,inv_pow]
    have u : 1 < (2:ℝ)^q := one_lt_pow₀ (by norm_num) h.ne'
    have y : (2:ℂ)^q ≠ 1 := by exact_mod_cast u.ne'
    field_simp
  exact d ▸ endpoints 0 h

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
