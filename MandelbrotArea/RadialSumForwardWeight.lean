module

public import MandelbrotArea.RadialSumForwardEntries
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
# Why only one matrix state contributes at the first moving order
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

public lemma zero (k : ℕ) : coeff (fun _ ↦ (0:ℂ)) k = 0 := by
  simp [coeff]

public lemma base (p m i : ℕ) : entry p 0 m i = fun _ ↦ if i=m then 1 else 0 := by
  funext c
  simp [entry,image,Polynomial.coeff_X_pow]

public theorem early (u : m < p) (d : k+i < n+m) :
    coeff (entry p n m i) k = 0 := by
  induction n generalizing k m with
  | zero =>
    rw [base]
    simp only [ite_eq_right (show i ≠ m by omega)]
    exact zero _
  | succ n ih =>
    by_cases e : Even (p+m)
    · rw [entry_coeff e]
      rw [Nat.even_iff] at e
      refine Finset.sum_eq_zero fun j h ↦ ?_
      rw [Finset.mem_range] at h
      split
      · rw [ih (by omega : j < p) (by omega),mul_zero]
      rw [mul_zero]
    rw [odd_entry e,zero]

public theorem off_order (u : m+2 < p) (d : k+i ≤ n+1+m) :
    coeff (entry p (n+1) m i) k = 0 := by
  by_cases e : Even (p+m)
  · rw [entry_coeff e]
    rw [Nat.even_iff] at e
    refine Finset.sum_eq_zero fun j h ↦ ?_
    rw [Finset.mem_range] at h
    split
    · rw [early (by omega : j < p) (by omega),mul_zero]
    rw [mul_zero]
  rw [odd_entry e,zero]

public theorem lower_entry (u : m < p) (v : m+2 ≠ p) (t : 0 < n) :
    coeff (entry p n m m) n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases d : m+1 = p
    · rw [odd_entry (by rw [Nat.even_iff]; omega),zero]
    exact off_order (by omega) (by omega)

@[expose] public def growth (p : ℕ) : ℂ := (2:ℂ)^(p+1)*(1-(p:ℂ))

public theorem edge (u : m+2 = p) (n : ℕ) :
    coeff (entry p n m m) n = growth p ^ n := by
  induction n with
  | zero => simp [base,Reversion.zero]
  | succ n ih =>
    rw [entry_coeff (by rw [Nat.even_iff]; omega : Even (p+m)),
      Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (show m < (p+m)/2+1 by omega))]
    · rw [show (p+m)/2-m=1 by omega,ite_eq_left (show 1 ≤ n+1 by omega),Nat.add_sub_cancel,ih,
        pow_succ' (growth p),factor,show (p+m)/2=m+1 by omega,show m+1-m=1 by omega,pow_one,
        Nat.choose_succ_self_right,growth]
      subst p
      push_cast
      ring
    intro j h v
    rw [Finset.mem_range] at h
    split
    · have e : coeff (entry p n j m) (n+1-((p+m)/2-j)) = 0 := by
        cases n with
        | zero =>
          rw [base]
          simp only [ite_eq_right (Ne.symm v)]
          exact zero _
        | succ n =>
          by_cases y : j = m+1
          · rw [odd_entry (by rw [Nat.even_iff]; omega),zero]
          exact off_order (by omega) (by omega)
      rw [e,mul_zero]
    rw [mul_zero]

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
