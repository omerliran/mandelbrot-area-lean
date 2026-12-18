module

public import MandelbrotArea.RadialSumTipVariance
public import MandelbrotArea.InverseRecurrence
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
# The inverse Taylor coefficient over every embedding of the center field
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

public abbrev Place := K →+* ℂ
public abbrev basePlace : Place := K.val.toRingHom

@[expose] public def Lift (f : Place → ℂ) := ∃ u : K, ∀ σ : Place, σ u = f σ

namespace Lift

variable {F G : Place → ℂ}

public lemma zero : Lift (fun _ ↦ 0) := ⟨0,fun σ ↦ map_zero σ⟩

public lemma one : Lift (fun _ ↦ 1) := ⟨1,fun σ ↦ map_one σ⟩

public lemma two : Lift (fun _ ↦ 2) := ⟨2,fun σ ↦ map_ofNat σ 2⟩

public lemma add (u : Lift F) (v : Lift G) : Lift (fun σ ↦ F σ + G σ) := by
  obtain ⟨x,a⟩ := u
  obtain ⟨y,b⟩ := v
  exact ⟨x+y,fun σ ↦ by rw [map_add,a,b]⟩

public lemma sub (u : Lift F) (v : Lift G) : Lift (fun σ ↦ F σ - G σ) := by
  obtain ⟨x,a⟩ := u
  obtain ⟨y,b⟩ := v
  exact ⟨x-y,fun σ ↦ by rw [map_sub,a,b]⟩

public lemma mul (u : Lift F) (v : Lift G) : Lift (fun σ ↦ F σ * G σ) := by
  obtain ⟨x,a⟩ := u
  obtain ⟨y,b⟩ := v
  exact ⟨x*y,fun σ ↦ by rw [map_mul,a,b]⟩

public lemma div (u : Lift F) (v : Lift G) : Lift (fun σ ↦ F σ / G σ) := by
  obtain ⟨x,a⟩ := u
  obtain ⟨y,b⟩ := v
  exact ⟨x/y,fun σ ↦ by rw [map_div₀,a,b]⟩

public lemma sum {F : Place → ℕ → ℂ} (a : ∀ i, Lift (fun σ ↦ F σ i)) (k : ℕ) :
    Lift (fun σ ↦ ∑ i ∈ Finset.range k, F σ i) := by
  unfold Lift at a
  choose x h using a
  exact ⟨∑ i ∈ Finset.range k, x i,fun σ ↦ by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ h i σ⟩

public lemma crit (x : K) (n : ℕ) : Lift (fun σ ↦ critical n (σ x)) := by
  have h : Lift (fun σ ↦ σ x) := ⟨x,fun _ ↦ rfl⟩
  induction n with
  | zero => exact h
  | succ n ih =>
    change Lift (fun σ ↦ critical n (σ x)^2 + σ x)
    simp only [sq]
    exact (ih.mul ih).add h

public lemma tangent (x : K) (n : ℕ) : Lift (fun σ ↦ dyn (σ x) n) := by
  induction n with
  | zero => exact one
  | succ n ih =>
    simp only [dyn_succ]
    exact (two.mul (crit x n)).mul ih

public lemma sensitivity (x : K) (n : ℕ) : Lift (fun σ ↦ Jet.sensitivity (σ x) n) := by
  induction n with
  | zero => exact one
  | succ n ih =>
    simp only [Jet.sensitivity]
    exact ((two.mul (crit x n)).mul ih).add one

public lemma conv {F G : Place → ℕ → ℂ}
    (a : ∀ i, Lift (fun σ ↦ F σ i)) (b : ∀ i, Lift (fun σ ↦ G σ i)) (k : ℕ) :
    Lift (fun σ ↦ Jet.conv (F σ) (G σ) k) :=
  sum (F:=fun σ i ↦ F σ i * G σ (k-i)) (fun i ↦ (a i).mul (b (k-i))) _

end Lift

@[expose] public def LiftRow (X : Place → Jet.Row) := ∀ i,
  Lift (fun σ ↦ (X σ i).1) ∧ Lift (fun σ ↦ (X σ i).2)

public lemma LiftRow.step {X : Place → Jet.Row} (h : LiftRow X) (n : ℕ) :
    LiftRow (fun σ ↦ Jet.step (X σ) n) := by
  induction n with
  | zero =>
    intro i
    exact ⟨(h i).2,by simp only [Jet.step]; split_ifs <;> first | exact Lift.one | exact Lift.zero⟩
  | succ n ih =>
    let A := fun σ i ↦ (Jet.step (X σ) n i).1
    let B := fun σ i ↦ (Jet.step (X σ) n i).2
    have a (i : ℕ) : Lift (fun σ ↦ A σ i) := (ih i).1
    have b (i : ℕ) : Lift (fun σ ↦ B σ i) := (ih i).2
    exact fun i ↦ ⟨(Lift.conv a a i).add (h i).1,Lift.two.mul (Lift.conv a b i)⟩

public theorem lifted_build (x : K) (n k : ℕ) :
    LiftRow (fun σ ↦ Jet.build (σ x) n k) := by
  induction k with
  | zero =>
    intro i
    simp only [Jet.build]
    split_ifs
    · exact ⟨⟨x,fun _ ↦ rfl⟩,Lift.zero⟩
    exact ⟨Lift.zero,Lift.zero⟩
  | succ k ih =>
    intro i
    by_cases l : i = k+1
    · subst i
      have t : Lift (fun _ ↦ if k+1=1 then 1 else 0) := by
        split_ifs <;> first | exact Lift.one | exact Lift.zero
      have v := ih.step (n+1) (k+1)
      have u := (t.sub v.2).div (Lift.two.mul (Lift.tangent x n))
      simp only [Jet.build,ite_true,Jet.solve]
      exact ⟨(u.sub v.1).div (Lift.sensitivity x n),u⟩
    simp only [Jet.build,ite_eq_right l]
    exact ih i

public theorem lifted_value (x : K) (n k : ℕ) :
    Lift (fun σ ↦ Jet.value (σ x) n k) := (lifted_build x n k k).1

end TracePair

end
end MandelbrotArea.Periods.RadialSum
