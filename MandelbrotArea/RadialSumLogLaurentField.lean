module

public import MandelbrotArea.RadialSumLogLaurentArithmetic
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
# Rational functions with no denominator zeros on the set of evaluation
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

namespace Post.Laurent

open Polynomial
variable {S : Set ℂ}

@[expose] public def RationalOn (S : Set ℂ) (f : ℂ → ℂ) :=
  ∃ P D : ℚ[X], ∀ w ∈ S, aeval w D ≠ 0 ∧ f w = aeval w P / aeval w D

namespace RationalOn

public lemma input : RationalOn S (fun w ↦ w) :=
  ⟨X,1,fun w _ ↦ by rw [map_one,aeval_X,div_one]; exact ⟨one_ne_zero,rfl⟩⟩

public lemma const (a : z ∈ Q) : RationalOn S (fun _ ↦ z) := by
  obtain ⟨q,rfl⟩ := q_iff.mp a
  exact ⟨C q,1,fun w _ ↦ by rw [map_one,aeval_C,div_one]; exact ⟨one_ne_zero,rfl⟩⟩

public lemma add (h : RationalOn S f) (d : RationalOn S g) : RationalOn S (fun w ↦ f w+g w) := by
  obtain ⟨A,B,e⟩ := h
  obtain ⟨P,D,t⟩ := d
  refine ⟨A*D+P*B,B*D,fun w a ↦ ?_⟩
  obtain ⟨u,i⟩ := e w a
  obtain ⟨v,j⟩ := t w a
  simp only [map_mul,map_add,map_mul,map_mul,i,j]
  exact ⟨mul_ne_zero u v,by field_simp⟩

public lemma sub (h : RationalOn S f) (d : RationalOn S g) : RationalOn S (fun w ↦ f w-g w) := by
  obtain ⟨A,B,e⟩ := h
  obtain ⟨P,D,t⟩ := d
  refine ⟨A*D-P*B,B*D,fun w a ↦ ?_⟩
  obtain ⟨u,i⟩ := e w a
  obtain ⟨v,j⟩ := t w a
  simp only [map_mul,map_sub,map_mul,map_mul,i,j]
  exact ⟨mul_ne_zero u v,by field_simp⟩

public lemma mul (h : RationalOn S f) (d : RationalOn S g) : RationalOn S (fun w ↦ f w*g w) := by
  obtain ⟨A,B,e⟩ := h
  obtain ⟨P,D,t⟩ := d
  refine ⟨A*P,B*D,fun w a ↦ ?_⟩
  obtain ⟨u,i⟩ := e w a
  obtain ⟨v,j⟩ := t w a
  simp only [map_mul,map_mul,i,j]
  exact ⟨mul_ne_zero u v,div_mul_div_comm _ _ _ _⟩

public lemma div (h : RationalOn S f) (d : RationalOn S g) (b : ∀ w ∈ S, g w ≠ 0) :
    RationalOn S (fun w ↦ f w/g w) := by
  obtain ⟨A,B,e⟩ := h
  obtain ⟨P,D,t⟩ := d
  refine ⟨A*D,B*P,fun w a ↦ ?_⟩
  obtain ⟨u,i⟩ := e w a
  obtain ⟨v,j⟩ := t w a
  have s : aeval w P ≠ 0 := fun l ↦ b w a (by rw [j,l,zero_div])
  simp only [map_mul,map_mul,i,j]
  exact ⟨mul_ne_zero u s,by field_simp⟩

public lemma pow (h : RationalOn S f) (n : ℕ) : RationalOn S (fun w ↦ f w^n) := by
  obtain ⟨A,B,e⟩ := h
  refine ⟨A^n,B^n,fun w a ↦ ?_⟩
  obtain ⟨u,i⟩ := e w a
  simp only [map_pow,map_pow,i]
  exact ⟨pow_ne_zero _ u,div_pow _ _ _⟩

public lemma sum {ι : Type} (s : Finset ι) (F : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, RationalOn S (F i)) :
    RationalOn S (fun w ↦ ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (S:=S) Q.zero_mem)
  | @insert i s t ih =>
    simp only [Finset.sum_insert t]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j d ↦ h j (Finset.mem_insert_of_mem d)))

end RationalOn

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
