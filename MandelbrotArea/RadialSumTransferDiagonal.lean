module

public import MandelbrotArea.RadialSumTransferEntry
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
# All coefficients near and beyond the first nonzero diagonal
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Transfer

open Susceptibility Rotation Deform Forward
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ}

public lemma below (t : 0 < n) (e : k+2*m < p) :
    coeff (entry p n k k) m = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  by_cases y : Even (p+k)
  · rw [entry_coeff y]
    rw [Nat.even_iff] at y
    refine Finset.sum_eq_zero fun i d ↦ ?_
    rw [Finset.mem_range] at d
    split
    · rw [early (by omega : i < p) (by omega),mul_zero]
    rw [mul_zero]
  rw [odd_entry y,Forward.zero]

public lemma outside (t : 0 < n) (e : 0 < m)
    (l : k ∉ (Finset.Icc 1 m).image (fun i ↦ p-2*i)) :
    coeff (entry p n k k) m = 0 := by
  rcases lt_trichotomy k p with y|rfl|y
  · by_cases h : Even (p+k)
    · rw [Nat.even_iff] at h
      exact below t (by
        by_contra i
        exact l (Finset.mem_image.mpr ⟨(p-k)/2,Finset.mem_Icc.mpr (by omega),by omega⟩))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
    rw [odd_entry h,Forward.zero]
  · rw [Forward.central,coeff,iteratedDeriv_const,ite_eq_right e.ne',zero_div]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [above_zero y,Forward.zero]

public theorem diagonal_coeff (t : 0 < n) (e : 0 < m) (u : 2*m ≤ p) (v : p < 2^n) :
    coeff (Forward.diagonal p n) m = ((2:ℂ)^(p+1))^n * closed (-(p:ℂ)) n m := by
  have l : (Finset.Icc 1 m).image (fun i ↦ p-2*i) ⊆ Finset.range (2^n) := by
    intro k a
    obtain ⟨i,b,rfl⟩ := Finset.mem_image.mp a
    exact Finset.mem_range.mpr (by omega)
  have h : Set.InjOn (fun i ↦ p-2*i) (Finset.Icc 1 m : Finset ℕ) := by
    intro i a j b y
    have x := Finset.mem_Icc.mp a
    have z := Finset.mem_Icc.mp b
    dsimp only at y
    omega
  rw [show Forward.diagonal p n = fun c ↦ ∑ i ∈ Finset.range (2^n), entry p n i i c from rfl,
    LogMean.Post.Laurent.sum_coeff _ (fun i ↦ entry p n i i) (fun _ _ ↦ entry_analytic _ _ _ _),
    ←Finset.sum_subset l (fun _ _ b ↦ outside t e b),Finset.sum_image h,closed,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i b ↦ ?_
  obtain ⟨y,w⟩ := Finset.mem_Icc.mp b
  exact chain_entry y (by omega) (by omega) (by omega) n

end TracePair.Transfer

end
end MandelbrotArea.Periods.RadialSum
