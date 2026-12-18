module

public import MandelbrotArea.RadialSumPairMixed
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
# Power sums of the period-p charts at and beyond the dimension threshold
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

@[expose] public def chartPower (p k m : ℕ) :=
  ∑ u : Node p, coeff (fun z ↦ (inverseBranch (central u.val)).g z ^ m) k

public theorem row_eq (t : 0 < p) (u : 0 < k) (m : ℕ) :
    (m+1:ℂ) * row (p*k-1) p m = (p*k:ℂ) * chartPower p k (m+1) := by
  have y := Nat.mul_pos t u
  have d : p ∣ p*k-1+1 := by rw [Nat.sub_add_cancel y]; exact dvd_mul_right _ _
  let F := fun a : ↑centers ↦ coeff (fun z ↦ (inverseBranch a).g z ^ (m+1)) k
  have h : chartPower p k (m+1) = ∑ a ∈ exactCenters p, F a := by
    rw [centers_eq,Finset.sum_image Tip.inject_central.injOn,
      ← Finset.sum_attach (Collar.block p) (fun U ↦ F (central U))]
    rfl
  rw [h,row,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a l ↦ ?_
  have r : a ∈ Susceptibility.roots (p*k-1) := root_iff.mpr (by rwa [exactCenter_iff.mp l])
  have b : tested (p*k-1) a.val (· ^ m) = kernel (p*k-1) a (· ^ m) :=
    tested_root a r (analyticAt_id.pow m)
  rw [b,power_kernel r,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel y,exactCenter_iff.mp l,
    Nat.mul_div_cancel_left _ t,Nat.cast_mul]

public theorem above (t : 0 < p) (u : 0 < k) (v : 0 < m) (d : 2*m < p*k) :
    chartPower p k m = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  have h := row_eq t u m
  rw [row_zero t u d,mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast (Nat.mul_pos t u).ne')

public theorem midpoint (t : 0 < p) (u : 0 < d) :
    chartPower p (2*d) (p*d) = (Arithmetic.count p:ℂ) * (-4:ℂ)⁻¹ ^ (p*d) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos t u).ne'
  rw [Nat.succ_eq_add_one] at e
  have b := row_eq t (show 0 < 2*d by omega) m
  rw [row_even t u e,← Nat.cast_succ,Nat.succ_eq_add_one,← e,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at b
  apply mul_left_cancel₀ (show (p:ℂ)*(2*d) ≠ 0 by exact_mod_cast (Nat.mul_pos t (show 0 < 2*d by omega)).ne')
  rw [← b,pow_mul,inv_pow,inv_pow,inv_pow]
  ring

public theorem sum_zero (t : 0 < p) (u : 0 < k) (d : 2 < p*k) :
    ∑ i : Node p, column k i = 0 := by
  have h := above t u (by decide : 0 < 1) (by simpa)
  simpa only [chartPower,pow_one,column,coefficient,coeff] using h

public theorem residue_zero (t : 0 < p) (u : 0 < k) (d : 2 < p*k) :
    Arithmetic.residue p (Arithmetic.jet p k) = 0 := by
  apply Rat.cast_injective (α:=ℂ)
  simpa only [pow_one,Rat.cast_zero,sum_zero t u d] using Arithmetic.power_trace p k 1

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
