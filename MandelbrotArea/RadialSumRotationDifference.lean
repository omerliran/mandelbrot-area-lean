module

public import MandelbrotArea.RadialSumRotationGroup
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
# Finite differences of the normalized inverse power rows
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

variable {A B : ℕ → ℂ} {D E : ℕ}

@[expose] public def delta (A : ℕ → ℂ) (n : ℕ) := A (n+1) - A n

@[expose] public def Degree : ℕ → (ℕ → ℂ) → Prop
  | 0, A => ∀ n, A n = A 0
  | d+1, A => Degree d (delta A)

public lemma Degree.congr (h : Degree D A) (e : ∀ n, B n = A n) : Degree D B :=
  (funext e).symm ▸ h

public lemma Degree.constant (D : ℕ) (a : ℂ) : Degree D (fun _ ↦ a) := by
  induction D generalizing a with
  | zero => exact fun _ ↦ rfl
  | succ d ih => exact ih (a-a)

public lemma Degree.next (h : Degree D A) : Degree (D+1) A := by
  induction D generalizing A with
  | zero =>
    exact (Degree.constant 0 0).congr (B:=delta A) fun i ↦ by
      change ∀ i, A i = A 0 at h
      rw [delta,h (i+1),h i,sub_self]
  | succ d ih => exact ih (A:=delta A) h

public lemma Degree.mono (h : Degree D A) (l : D ≤ E) : Degree E A := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.next

public lemma Degree.add (h : Degree D A) (v : Degree D B) :
    Degree D (fun i ↦ A i + B i) := by
  induction D generalizing A B with
  | zero =>
    rw [Degree] at *
    exact fun i ↦ by rw [h i,v i]
  | succ d ih =>
    rw [Degree] at *
    exact (ih h v).congr fun i ↦ by simp only [delta]; ring

public lemma Degree.scale (h : Degree D A) (a : ℂ) :
    Degree D (fun i ↦ a * A i) := by
  induction D generalizing A with
  | zero =>
    rw [Degree] at *
    exact fun i ↦ by rw [h i]
  | succ d ih =>
    rw [Degree] at *
    exact (ih h).congr fun i ↦ by rw [delta,delta,mul_sub]

public lemma Degree.sub (h : Degree D A) (v : Degree D B) :
    Degree D (fun i ↦ A i - B i) :=
  (h.add (v.scale (-1))).congr fun i ↦ by ring

public lemma Degree.reflected (h : Degree D A) :
    Degree D (fun i ↦ conj (A i)) := by
  induction D generalizing A with
  | zero =>
    rw [Degree] at *
    exact fun i ↦ by rw [h i]
  | succ d ih =>
    rw [Degree] at *
    exact (ih h).congr fun i ↦ by rw [delta,delta,map_sub]

public lemma Degree.sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, Degree D (F i)) : Degree D (fun n ↦ ∑ i ∈ s, F i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Degree.constant _ _
  | @insert i s e ih =>
    simp only [Finset.sum_insert e]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ d ↦ h _ (Finset.mem_insert_of_mem d))

public lemma Degree.translate (h : Degree D A) (c : ℕ) :
    Degree D (fun i ↦ A (i+c)) := by
  induction D generalizing A with
  | zero =>
    rw [Degree] at *
    exact fun i ↦ (h _).trans (h _).symm
  | succ d ih =>
    rw [Degree] at *
    exact (ih h).congr fun i ↦ by simp only [delta]; rw [add_right_comm i 1 c]

public lemma Degree.linear : Degree 1 (fun i : ℕ ↦ (i+1:ℂ)) := by
  rw [Degree,Degree]
  intro i
  simp [delta]

public lemma Degree.choose (j : ℕ) : Degree j (fun i ↦ ((i+j).choose j:ℂ)) := by
  induction j with
  | zero => simp [Degree]
  | succ j ih =>
    rw [Degree]
    exact (ih.translate 1).congr fun i ↦ by
      dsimp only [delta]
      rw [show i+1+(j+1)=(i+(j+1)).succ by omega,show j+1=j.succ from rfl,
        Nat.choose_succ_succ,Nat.cast_add,show i+1+j=i+j.succ by omega]; ring

variable {A B : ℕ → ℂ} {D E : ℕ}

public lemma Degree.dilate (h : Degree D A) (c : ℕ) :
    Degree D (fun i ↦ A (c*i)) := by
  induction D generalizing A with
  | zero =>
    rw [Degree] at *
    exact fun i ↦ (h _).trans (h _).symm
  | succ d ih =>
    rw [Degree] at *
    have y (r : ℕ) (_ : r ∈ Finset.range c) := ih (h.translate r)
    refine (Degree.sum _ y).congr fun i ↦ ?_
    dsimp only [delta]
    have v := Finset.sum_range_sub (fun k ↦ A (c*i+k)) c
    simp only [← add_assoc,add_zero] at v
    rw [mul_add,mul_one,v]

public lemma Degree.mul (h : Degree D A) (v : Degree E B) :
    Degree (D+E) (fun i ↦ A i * B i) := by
  induction D generalizing A E B with
  | zero =>
    rw [zero_add]
    rw [Degree] at h
    exact (v.scale (A 0)).congr fun i ↦ by rw [h i]
  | succ d ih =>
    induction E generalizing B with
    | zero =>
      rw [Degree] at v
      exact (h.scale (B 0)).congr fun i ↦ by rw [v i,mul_comm]
    | succ e u =>
      rw [Nat.add_succ,Degree]
      have y := ih (A:=delta A) h (v.translate 1)
      rw [show d+1+e=d+(e+1) by omega]
      have b := u (B:=delta B) v
      rw [show d+1+e=d+(e+1) by omega] at b
      exact (y.add b).congr fun i ↦ by simp only [delta]; ring

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
