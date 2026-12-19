module

public import MandelbrotArea.RadialSumCandidateGridAdaptivePropagation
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
# Disjoint blocks of certified conjugate components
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

namespace Blocks

variable {Q : ↑components → Prop} {select : ℕ → Bool}
  {h s t : ℕ} {X Y Z : ℤ} {P : ℕ → Prop} {F : Seed → Bool}

@[expose] public def PacketFor (Q : ↑components → Prop) (P : ℕ → Prop) (h : ℕ) (X Y : ℤ) (t : ℕ) :=
  X ≤ Y ∧ ∃ S : Finset ↑components,
    (∀ U ∈ S, Q U ∧ P (period U) ∧ Inside h X Y U) ∧
    2 * mass t ≤ ∑ U ∈ S, volume.real U.val

@[expose] public def testFor (select : ℕ → Bool) (h : ℕ) (F : Seed → Bool) (X Y : ℤ) : List Seed → Bool
  | [] => decide (X ≤ Y)
  | u::us => decide (X + margin h < u.c.x) && decide ((margin h:ℤ) < u.c.y) &&
    select (u.n+1) && F u &&
    testFor select h F (u.c.x+margin h) Y us

@[expose] public def high (h : ℕ) (u : Seed) : Bool :=
  decide (18 ≤ u.n) && Adaptive.visit h u.c u.t (Adaptive.frame h u.c) u.n

public lemma cut_mono (h : ℕ) (b : X ≤ Y) : cut h X ≤ cut h Y :=
  div_le_div_of_nonneg_right (by exact_mod_cast b) (pos h).le

public lemma PacketFor.append (l : PacketFor Q P h X Y s) (r : PacketFor Q P h Y Z t) :
    PacketFor Q P h X Z (s+t) := by
  obtain ⟨a,S,n,m⟩ := l
  obtain ⟨b,T,c,d⟩ := r
  have w : Disjoint S T := Finset.disjoint_left.mpr fun U i j ↦
    (n U i).2.2.2.not_gt (c U j).2.2.1
  refine ⟨a.trans b,S ∪ T,?_,?_⟩
  · intro U u
    rcases Finset.mem_union.mp u with i|i
    · obtain ⟨g,v,p,q⟩ := n U i
      exact ⟨g,v,p,q.trans (cut_mono h b)⟩
    · obtain ⟨g,v,p,q⟩ := c U i
      exact ⟨g,v,(cut_mono h a).trans_lt p,q⟩
  · rw [Finset.sum_union w,show mass (s+t) = mass s + mass t by
      rw [mass,mass,mass,Nat.cast_add,add_div,add_mul]]
    linarith

@[expose] public def Hits (z : ℂ) (h n t : ℕ) :=
  ∃ U : ↑components, period U = n+1 ∧ mass t ≤ volume.real U.val ∧
    dist (central U).val z ≤ radius h

@[expose] public def Sound (P : ℕ → Prop) (h : ℕ) (F : Seed → Bool) :=
  ∀ u, F u = true → P (u.n+1) ∧ Hits (u.c.val h) h u.n u.t ∧
    Hits (conj (u.c.val h)) h u.n u.t

public lemma cut_shift (h : ℕ) (X : ℤ) :
    cut h (X+margin h) = cut h X + radius h := by
  have a : (margin h:ℝ)/L h = radius h := by
    rw [margin,L,radius]
    push_cast
    have m := Grid.size h
    have v : (0:ℝ) < pad := by unfold pad; positivity
    field_simp
  unfold cut
  rw [Int.cast_add,Int.cast_natCast,add_div,a]

private lemma between {u : Seed} (p : X + margin h < u.c.x)
    (q : (margin h:ℤ) < u.c.y) (d : select (u.n+1) = true)
    (e : ∀ T : ↑components, select (period T) = true → Q T)
    (j : Sound P h F) (f : F u = true) : PacketFor Q P h X (u.c.x+margin h) u.t := by
  obtain ⟨A,⟨U,a,b,c⟩,⟨V,a',b',c'⟩⟩ := j u f
  have l : cut h X + radius h < (u.c.val h).re := by
    rw [← cut_shift]
    exact div_lt_div_of_pos_right (by exact_mod_cast p) (pos h)
  have y : radius h < (u.c.val h).im := by
    have r : cut h (margin h) = radius h := by simpa [cut] using cut_shift h 0
    rw [← r]
    exact div_lt_div_of_pos_right (by exact_mod_cast q) (pos h)
  rw [dist_eq_norm] at c c'
  have k₀ := (Complex.abs_im_le_norm _).trans c
  have k₁ := (Complex.abs_im_le_norm _).trans c'
  rw [Complex.sub_im] at k₀
  rw [Complex.sub_im,Complex.conj_im] at k₁
  have k : U ≠ V := by
    intro m
    rw [m] at k₀
    linarith [(abs_le.mp k₀).1,(abs_le.mp k₁).2]
  have w (T : ↑components) (a : period T = u.n+1)
      (m : |(central T).val.re-(u.c.val h).re| ≤ radius h) :
      Q T ∧ P (period T) ∧ Inside h X (u.c.x+margin h) T := by
    refine ⟨e T (a.symm ▸ d),a.symm ▸ A,?_⟩
    rw [Inside,cut_shift]
    change _ ∧ _ ≤ (u.c.val h).re + _
    constructor <;> linarith [(abs_le.mp m).1,(abs_le.mp m).2]
  refine ⟨by omega,{U,V},?_,?_⟩
  · intro T m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact w _ a ((Complex.abs_re_le_norm _).trans c)
    · exact w _ a' (by simpa using (Complex.abs_re_le_norm _).trans c')
  · rw [Finset.sum_pair k]
    linarith

public theorem collectFor {us : List Seed}
    (e : ∀ T : ↑components, select (period T) = true → Q T)
    (q : Sound P h F) (k : testFor select h F X Y us = true) :
    PacketFor Q P h X Y (total us) := by
  induction us generalizing X with
  | nil =>
    simp only [testFor,decide_eq_true_eq] at k
    exact ⟨k,∅,by simp,by simp [total,mass]⟩
  | cons u us ih =>
    simp only [testFor,Bool.and_eq_true,decide_eq_true_eq] at k
    exact (between k.1.1.1.1 k.1.1.1.2 k.1.1.2 e q k.1.2).append (ih k.2)

public theorem packetFor {us : List Seed}
    (e : ∀ T : ↑components, select (period T) = true → Q T) (q : Sound P h F)
    (k : testFor select h F X Y us = true ∧ total us = t) : PacketFor Q P h X Y t :=
  k.2 ▸ collectFor e q k.1

@[expose] public def oddFromFive (n : ℕ) : Bool := decide (5 ≤ n ∧ ¬ 2 ∣ n)

public abbrev Packet := PacketFor Chosen
public abbrev test := testFor oddFromFive

public theorem collect {us : List Seed} (q : Sound P h F) (k : test h F X Y us = true) :
    Packet P h X Y (total us) :=
  collectFor (fun _ b ↦ by simpa only [oddFromFive,decide_eq_true_eq,Chosen] using b) q k

public theorem packet {us : List Seed} (q : Sound P h F)
    (k : test h F X Y us = true ∧ total us = t) : Packet P h X Y t :=
  k.2 ▸ collect q k.1

end Blocks

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
