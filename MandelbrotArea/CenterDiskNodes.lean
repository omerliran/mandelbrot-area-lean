module

public import MandelbrotArea.CenterDiskDensity
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Precritical tails and survival in the specified source
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Trail
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {J L : ℂ → Set ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
/-- A finite prehistory of zero entirely in the original source. -/
@[expose] public def Ends (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (x : ℂ) : Prop :=
  (∀ i ≤ n, f^[i] x ∈ U) ∧ f^[n] x = 0

public lemma Ends.mem (s : Ends f U n x) : x ∈ U := s.1 0 (Nat.zero_le _)

public lemma Ends.parent (s : Ends f U (n+1) x) : Ends f U n (f x) := by
  refine ⟨fun i l ↦ ?_,?_⟩
  · rw [← iterate_succ_apply]; exact s.1 _ (Nat.succ_le_succ l)
  rw [← iterate_succ_apply]; exact s.2

public lemma Ends.child (s : Ends f U n (f x)) (p : x ∈ U) : Ends f U (n+1) x := by
  refine ⟨fun i l ↦ ?_,by rw [iterate_succ_apply];exact s.2⟩
  cases i with
  | zero => exact p
  | succ i => rw [iterate_succ_apply]; exact s.1 _ (Nat.le_of_succ_le_succ l)

public lemma Ends.depth (s : Ends f U n x) (t : Ends f U m x)
    (h : ∀ i, ¬Ends f U (i+1) 0) : n = m := by
  have a {i j : ℕ} (s : Ends f U i x) (t : Ends f U j x) (d : i < j) : False := by
    apply h (j-i-1)
    rw [← s.2]
    refine ⟨fun k l ↦ ?_,?_⟩
    · rw [← iterate_add_apply];exact t.1 _ (by omega)
    rw [← iterate_add_apply,show j-i-1+1+i = j by omega];exact t.2
  exact le_antisymm (le_of_not_gt (a t s)) (le_of_not_gt (a s t))

@[expose] public def deep (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) :=
  {x | ∃ i ≥ n, Ends f U i x}

public lemma enter (s : QuadraticLike f U V) (m : x ∈ closure (deep f U (n+1))) :
    x ∈ U ∧ f x ∈ closure (deep f U n) := by
  have h : deep f U n ⊆ closure U := by
    rintro _ ⟨_,_,i⟩
    exact subset_closure i.mem
  have j := s.proper _ ((closure_minimal h isClosed_closure).trans s.inside)
    (s.relatively_compact.closure_of_subset h)
  refine (show x ∈ U ∩ f ⁻¹' closure (deep f U n) from closure_minimal ?_ j.isClosed m)
  rintro _ ⟨i,l,v⟩
  cases i with
  | zero => omega
  | succ i => exact ⟨v.mem,subset_closure ⟨i,Nat.le_of_succ_le_succ l,v.parent⟩⟩

public lemma survivor (s : QuadraticLike f U V) (m : ∀ i, x ∈ closure (deep f U i)) :
    x ∈ filled f U := by
  intro n
  induction n generalizing x with
  | zero => exact (enter s (m 1)).1
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih (fun i ↦ (enter s (m (i+1))).2)

public lemma nodes (s : Principal f U a H) (h : a ∈ M) (m : (quad a)^[n] z = 0) :
    Ends f U n (H.symm z) := by
  have b : z ∈ boundedSet a :=
    bounded_back (n:=n) (by rw [m,boundedSet_eq h];exact Julia.origin h)
  rw [← s.image] at b
  obtain ⟨x,t,rfl⟩ := b
  rw [H.symm_apply_apply]
  refine ⟨fun i _ ↦ t i,H.injective ?_⟩
  obtain ⟨D,_,j,_,q⟩ := s.near
  have e (i) : H (f^[i] x) = (quad a)^[i] (H x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have g : f^[i] x ∈ filled f U := fun k ↦ by rw [← iterate_add_apply]; exact t _
      rw [iterate_succ_apply',q _ (j g),ih,iterate_succ_apply']
  rw [e,m,s.zero]

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
