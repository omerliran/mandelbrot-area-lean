module

public import MandelbrotArea.RadialSumDeformInverse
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
# Positive frequencies and the principal part after scaling
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

variable {u v : ℂ}

@[expose] public def principal (d j : ℕ) (f : ℂ → ℂ) (s : ℂ) :=
  ∑ k ∈ Finset.range (j+1), s^k / s^j * selected d j f k

public theorem decompose (j : ℕ) (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (t : Inside a) (y : ‖v‖ = 1) (u : 0 < d) :
    HasSum (fun m : ℕ ↦ argument a v ^ (d*m) *
      (↑(d*m)*coeff f (d*m+j) * conj (coeff f (d*m+j))))
      (RadialSum.average d (fun x ↦ form j f a (x*v)) - principal d j f (argument a v)) := by
  have b := (hasSum_nat_add_iff' j).mpr (projected j h t y u)
  have c : (∑ k ∈ Finset.range j, argument a v ^ k / argument a v ^ j * selected d j f k) =
      principal d j f (argument a v) := by
    rw [principal,Finset.sum_range_succ]
    have l : selected d j f j = 0 := by simp [selected,energy]
    rw [l,mul_zero,add_zero]
  rw [c] at b
  have l (i : ℕ) (r : i ∉ range (fun k : ℕ ↦ d*k)) :
      argument a v ^ (i+j) / argument a v ^ j * selected d j f (i+j) = 0 := by
    rw [selected,show Rotation.separation j (i+j) = i by unfold Rotation.separation; omega,ite_eq_right,mul_zero]
    rintro ⟨k,e⟩
    exact r ⟨k,e.symm⟩
  have e : Injective (fun k : ℕ ↦ d*k) := fun _ _ s ↦ Nat.eq_of_mul_eq_mul_left u s
  refine ((e.hasSum_iff l).mpr b).congr_fun fun m ↦ ?_
  rw [comp_apply,selected,show Rotation.separation j (d*m+j) = d*m by unfold Rotation.separation; omega,
    ite_eq_left (dvd_mul_right _ _),energy,Nat.cast_add,add_sub_cancel_right,pow_add,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (argument_inside t y).1)]

@[expose] public def polar (j p d : ℕ) (s : ℂ) :=
  principal d (Rotation.shift j p) (regular j p) s

public theorem inverse_series (j p : ℕ) (t : Inside a) (y : ‖v‖ = 1) (u : 0 < d) :
    HasSum (fun k : ℕ ↦ Rotation.scale j * (argument a v ^ (d*k) *
      (↑(d*k) * Rotation.row j p (d*k) * conj (Rotation.row j p (d*k)))))
      (kernel p d (inverseMoment j) a v - Rotation.scale j * polar j p d (argument a v)) := by
  have h (i : ℕ) (_ : i ∈ Finset.range d) := inverse_mean j p t
    (show ‖rotor d ^ i * v‖ = 1 by rw [norm_mul,unit u,y,one_mul])
  rw [kernel,RadialSum.average,Finset.sum_congr rfl h,← Finset.mul_sum,mul_div_assoc,← mul_sub]
  exact (decompose _ (regular_holomorphic j p) t y u).mul_left _

public theorem polar_support (p : ℕ) (h : j+1 < p*d) (s : ℂ) : polar j p d s = 0 := by
  by_cases b : p = 1
  · subst p
    rw [one_mul] at h
    rw [polar,principal,Rotation.shift,ite_eq_left rfl]
    refine Finset.sum_eq_zero fun k e ↦ ?_
    have y := Finset.mem_range.mp e
    rw [selected]
    split_ifs with l
    · have r : Rotation.separation (j+1) k = 0 := Nat.eq_zero_of_dvd_of_lt l
        (by unfold Rotation.separation; omega)
      have x : k = j+1 := by unfold Rotation.separation at r; omega
      simp [energy,x]
    rw [mul_zero]
  simp [polar,principal,Rotation.shift,b,selected,energy]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
