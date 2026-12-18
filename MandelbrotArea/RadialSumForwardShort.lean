module

public import MandelbrotArea.RadialSumForwardReciprocal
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
# An explicit binomial correction for the inverse trace on the boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open LogMean Gap Rotation

public theorem short_coeff (M : Motion n) (u : 0 < k) (j : ℕ) :
    Rotation.short j n (n*k) = (j+1:ℂ) * coeff (Common.total M k) (j+1) / (↑(n*k):ℂ) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos M.pos u).ne'
  obtain ⟨N⟩ := has_motion (Nat.succ_pos m)
  have d : n ∣ m+1 := ⟨k,e.symm⟩
  have y := coeff_congr (Common.together M e) (j+1)
  have w {r : ℕ} (l : r = n*k) (T : Motion r) :
      (fun c ↦ M.reciprocal 1 c^k) =ᶠ[𝓝 0] T.reciprocal 1 := by
    subst r
    exact Common.fixed_power M T
  rw [coeff_add ((M.reciprocal_analytic 1 (one_phase _ M.pos)).fun_pow _)
    (Common.filtered_analytic d),coeff_congr (w e.symm N)] at y
  rw [Rotation.short,e,Common.aggregate_eq d,y,fixedTerm,Nat.cast_succ]
  have b := N.fixed_coeff j
  rw [Nat.cast_succ] at b
  have x : (m+1:ℂ) ≠ 0 := Post.Inverted.number m
  field_simp
  linear_combination -b

public theorem short_wall (t : 0 < n) (u : 0 < k) :
    Rotation.short (n-1) n (n*k) = ((2+2*(k:ℂ))^n-(2+k:ℂ)^n) / (k*2^(n*k):ℂ) := by
  obtain ⟨M⟩ := has_motion t
  rw [short_coeff M u,show (↑(n-1):ℂ)+1=n by exact_mod_cast Nat.sub_add_cancel t,Nat.sub_add_cancel t,←reciprocal_trace M k,Nat.cast_mul]
  have b : (n:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  have y : (k:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  field_simp

public theorem row_wall (h : q.Prime) (u : 0 < k) :
    row (q-1) q k = ((2+2*(k:ℂ))^q-(2+k:ℂ)^q) / (k*2^(q*k):ℂ)
      - (2:ℂ)⁻¹^(q*k) * ((q*k+2*(q-1)+1).choose (q-1):ℂ) := by
  have b := short_wall h.pos u
  rw [Rotation.short,Common.aggregate,h.divisors] at b
  rw [other_row h.one_lt,←b,
    ← show fixedTerm (q-1) (q*k) = (2:ℂ)⁻¹^(q*k) *
      ((q*k+2*(q-1)+1).choose (q-1):ℂ) by rfl,add_sub_cancel_right]
  simp [h.ne_one.symm,Nat.mul_div_cancel_left _ h.pos]

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
