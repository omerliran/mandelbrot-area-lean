module

public import MandelbrotArea.RadialSumCandidateGridFinal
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
# Disjoint components supplied by a sorted list of center certificates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

open scoped Classical

variable {h t : ℕ} {X : ℤ} {z₀ : ℂ} {M : ℝ}

@[expose] public def Chosen (U : ↑components) : Prop :=
  5 ≤ period U ∧ ¬ 2 ∣ period U

@[expose] public def mass (t : ℕ) : ℝ := (t:ℝ)/H*π

@[expose] public def cut (h : ℕ) (X : ℤ) := (X:ℝ)/L h

private lemma cut_add (h : ℕ) (X : ℤ) :
    cut h (X+margin h) = cut h X + radius h := by
  have a : (margin h:ℝ)/L h = radius h := by
    rw [margin,L,radius]
    push_cast
    have u := size h
    have b : 0 < (pad:ℝ) := by unfold pad; positivity
    field_simp
  unfold cut
  rw [Int.cast_add,Int.cast_natCast,add_div,a]

private lemma cut_lt {X Y : ℤ} (h : ℕ) (l : X < Y) : cut h X < cut h Y :=
  div_lt_div_of_pos_right (by exact_mod_cast l) (pos h)

private lemma component (a : Orbit.Certified z₀ (radius h) n M) (b : (t:ℝ)/H*M^2 ≤ 1)
    (d : 4 ≤ n) (e : n % 2 = 0) :
    ∃ U, Chosen U ∧ mass t ≤ volume.real U.val ∧
      |(central U).val.re-z₀.re| ≤ radius h ∧ |(central U).val.im-z₀.im| ≤ radius h := by
  obtain ⟨U,f,g,k⟩ := a.component
  have p := Collar.mem_block.mp f
  refine ⟨U,⟨by omega,by omega⟩,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ t/H)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left measureReal_nonneg b
  · rw [dist_eq_norm] at g
    exact (Complex.abs_re_le_norm _).trans g
  · rw [dist_eq_norm] at g
    exact (Complex.abs_im_le_norm _).trans g

@[expose] public def Inside (h : ℕ) (X Y : ℤ) (U : ↑components) :=
  cut h X < (central U).val.re ∧ (central U).val.re ≤ cut h Y

public theorem separate {u : Seed} (a : u.check h X = true) :
    ∃ U V, U ≠ V ∧
      (Chosen U ∧ mass u.t ≤ volume.real U.val ∧ Inside h X (u.c.x+margin h) U) ∧
      (Chosen V ∧ mass u.t ≤ volume.real V.val ∧ Inside h X (u.c.x+margin h) V) := by
  simp only [Seed.check,Bool.and_eq_true,decide_eq_true_eq] at a
  have r : u.n ≤ h := a.1.1.2
  obtain ⟨s₀,f,g⟩ := trajectory (start h u.c) (by simpa using r) a.2
  rw [zero_add] at f
  obtain ⟨M,b,d⟩ := witness r f g
  obtain ⟨U,u₁,u₂,j,k⟩ := component b d a.1.1.1.2 a.1.2
  obtain ⟨V,v₁,v₂,j',k'⟩ := component b.conjugate d a.1.1.1.2 a.1.2
  have l : cut h X + radius h < (u.c.val h).re := by
    rw [← cut_add]
    exact cut_lt h a.1.1.1.1.1
  have y : radius h < (u.c.val h).im := by
    have w := cut_lt h a.1.1.1.1.2
    have z := cut_add h 0
    rw [zero_add,show cut h 0 = 0 by simp [cut],zero_add] at z
    rw [z] at w
    exact w
  rw [Complex.conj_re] at j'
  rw [Complex.conj_im] at k'
  refine ⟨U,V,?_,⟨u₁,u₂,?_⟩,⟨v₁,v₂,?_⟩⟩
  · intro e
    rw [e] at k
    linarith [(abs_le.mp k).1,(abs_le.mp k').2]
  · rw [Inside,cut_add]
    change _ ∧ _ ≤ (u.c.val h).re + _
    constructor <;> linarith [(abs_le.mp j).1,(abs_le.mp j).2]
  · rw [Inside,cut_add]
    change _ ∧ _ ≤ (u.c.val h).re + _
    constructor <;> linarith [(abs_le.mp j').1,(abs_le.mp j').2]

public theorem collect {us : List Seed} (a : check h X us = true) :
    ∃ S : Finset ↑components,
      (∀ U ∈ S, Chosen U ∧ cut h X < (central U).val.re) ∧
      2*mass (total us) ≤ ∑ U ∈ S, volume.real U.val := by
  induction us generalizing X with
  | nil => exact ⟨∅,by simp,by simp [mass,total]⟩
  | cons u us ih =>
    rw [check,Bool.and_eq_true] at a
    obtain ⟨U,V,k,⟨p,b,f⟩,q,c,g⟩ := separate a.1
    obtain ⟨S,t,d⟩ := ih a.2
    have r : U ∉ S := fun e ↦ f.2.not_gt (t U e).2
    have s : V ∉ S := fun e ↦ g.2.not_gt (t V e).2
    refine ⟨insert U (insert V S),?_,?_⟩
    · intro W e
      simp only [Finset.mem_insert] at e
      rcases e with rfl|rfl|v
      · exact ⟨p,f.1⟩
      · exact ⟨q,g.1⟩
      · exact ⟨(t W v).1,(f.1.trans_le f.2).trans (t W v).2⟩
    · rw [Finset.sum_insert (by simpa using And.intro k r),Finset.sum_insert s,total]
      have e : mass (u.t+total us) = mass u.t+mass (total us) := by
        rw [mass,mass,mass,Nat.cast_add,add_div,add_mul]
      rw [e]
      linarith

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
