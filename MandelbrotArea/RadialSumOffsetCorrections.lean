module

public import MandelbrotArea.RadialSumOffsetClosed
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
# Finite corrections to the algebraic generating function
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

open Laurent (RationalOn)
open Polynomial

namespace Closed
variable {s t : Seq}

public lemma zero : Closed (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ 0,⟨fun _ _ ↦ analyticAt_const,fun n ↦ ?_⟩,
    RationalOn.const Laurent.Q.zero_mem⟩
  cases n with
  | zero => rw [Reversion.zero,Rat.cast_zero]
  | succ n => rw [LogMean.Gap.const_coeff,Rat.cast_zero]

public lemma sum {ι : Type} (S : Finset ι) (F : ι → Seq) (h : ∀ i ∈ S, Closed (F i)) :
    Closed (fun j ↦ ∑ i ∈ S, F i j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a S e ih =>
    simp only [Finset.sum_insert e]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun i y ↦ h _ (Finset.mem_insert_of_mem y))

public lemma monomial (k : ℕ) : Closed (fun n ↦ if n = k then 1 else 0) := by
  refine ⟨fun z ↦ z^k,⟨fun _ _ ↦ analyticAt_id.fun_pow _,fun n ↦ ?_⟩,rational_arg.pow _⟩
  rw [Potential.monomial]
  split <;> simp_all

public lemma finite (d : ℕ) (h : ∀ n ≥ d, s n = 0) : Closed s := by
  let F := fun i n ↦ s i * if n = i then 1 else 0
  refine (sum (Finset.range d) F (fun i _ ↦ (monomial i).scale (s i))).congr fun n ↦ ?_
  by_cases e : n < d
  · rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr e)]
    · simp [F]
    exact fun i _ v ↦ by simp [F,Ne.symm v]
  rw [h n (not_lt.mp e)]
  apply Finset.sum_eq_zero
  intro i t
  rw [Finset.mem_range] at t
  simp [F,show n ≠ i by omega]

public theorem tail (h : Closed s) (d : ℕ) (l : ∀ n ≥ d, s n = t n) : Closed t := by
  have e : Closed (fun n ↦ t n-s n) := finite d fun n v ↦ sub_eq_zero.mpr (l n v).symm
  exact (h.add e).congr fun n ↦ add_sub_cancel _ _

public theorem evaluation (h : Closed s) :
    ∃ P D : ℚ[X], ∀ u ∈ domain, aeval u D ≠ 0 ∧
      HasSum (fun n ↦ (s n:ℂ) * (arg u)^n) (aeval u P / aeval u D) := by
  obtain ⟨f,t,P,D,b⟩ := h
  refine ⟨P,D,fun u d ↦ ?_⟩
  obtain ⟨l,v⟩ := b _ d
  rw [← v]
  exact ⟨l,t.sum d.1⟩

end Closed

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
