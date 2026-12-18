module

public import MandelbrotArea.RadialSumRotationParseval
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
# Finite and infinite frequencies of the angular averages
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

@[expose] public def separation (j k : ℕ) := j-k + (k-j)

public lemma mixed_mode (t : 0 < d) (j k : ℕ) :
    (∑ i ∈ Finset.range d, (rotor d ^ i)^j * conj ((rotor d ^ i)^k)) =
      if d ∣ separation j k then (d:ℂ) else 0 := by
  rcases le_total j k with h|h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    have v (i : ℕ) : (rotor d ^ i)^j * conj ((rotor d ^ i)^(j+n)) =
        conj ((rotor d ^ i)^n) := by
      rw [pow_add,map_mul,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,unit t]
      simp
    rw [Finset.sum_congr rfl (fun i _ ↦ v i),← map_sum,Affine.roots_moment t,
      show separation j (j+n) = n by unfold separation; omega]
    split <;> simp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  have v (i : ℕ) : (rotor d ^ i)^(k+n) * conj ((rotor d ^ i)^k) =
      (rotor d ^ i)^n := by
    rw [add_comm,pow_add,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,unit t]
    simp
  rw [Finset.sum_congr rfl (fun i _ ↦ v i),Affine.roots_moment t,
    show separation (k+n) k = n by unfold separation; omega]

@[expose] public def selected (d j : ℕ) (f : ℂ → ℂ) (k : ℕ) :=
  if d ∣ separation j k then energy j f k else 0

public lemma avg_spectrum (t : 0 < d) (j : ℕ)
    (h : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (selected d j f) (RadialSum.average d (normPair j f)) := by
  have y (i : ℕ) (_ : i ∈ Finset.range d) := parseval j h (unit t i)
  refine ((hasSum_sum y).div_const (d:ℂ)).congr_fun fun k ↦ ?_
  rw [selected,← Finset.sum_mul,mixed_mode t]
  split
  · exact (mul_div_cancel_left₀ _ (by exact_mod_cast t.ne')).symm
  rw [zero_mul,zero_div]

@[expose] public def principal (d j : ℕ) (f : ℂ → ℂ) :=
  ∑ k ∈ Finset.range (j+1), selected d j f k

public theorem positive_series (t : 0 < d) (j : ℕ)
    (h : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun m : ℕ ↦ (↑(d*m):ℂ) * coeff f (d*m+j) * conj (coeff f (d*m+j)))
      (RadialSum.average d (normPair j f) - principal d j f) := by
  have y := (hasSum_nat_add_iff' j).mpr (avg_spectrum t j h)
  have v : ∑ k ∈ Finset.range j, selected d j f k = principal d j f := by
    rw [principal,Finset.sum_range_succ]
    have a : selected d j f j = 0 := by simp [selected,energy]
    rw [a,add_zero]
  rw [v] at y
  have a (i : ℕ) (l : i ∉ range (fun k : ℕ ↦ d*k)) : selected d j f (i+j) = 0 := by
    rw [selected,show separation j (i+j) = i by unfold separation; omega,ite_eq_right]
    rintro ⟨k,e⟩
    exact l ⟨k,e.symm⟩
  have e : Injective (fun k : ℕ ↦ d*k) := fun _ _ u ↦ Nat.eq_of_mul_eq_mul_left t u
  refine ((e.hasSum_iff a).mpr y).congr_fun fun m ↦ ?_
  rw [comp_apply,selected,show separation j (d*m+j) = d*m by unfold separation; omega,
    ite_eq_left (dvd_mul_right _ _),energy,Nat.cast_add,add_sub_cancel_right]

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
