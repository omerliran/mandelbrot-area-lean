module

public import MandelbrotArea.CenterDiskLabel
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
# A bounded holomorphic motion of the full precritical tree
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
public lemma label_eq (s : Panel F J L c R) (e : Clear F J c R)
    (p : Label F J c R n f) (q : Label F J c R n g)
    (i : a ∈ ball c R) (k : f a = g a) : EqOn f g (ball c R) := by
  induction n generalizing f g with
  | zero => exact fun _ j ↦ (p.lands _ j).2.trans (q.lands _ j).2.symm
  | succ n ih =>
    have u := ih (p.parent s) (q.parent s) (congrArg (F a) k)
    obtain ⟨h,l,r,v,m⟩ := (p.parent s).pair s e
    have X := p.select s r v m
    have Y := q.select s r v (fun t j ↦ by
      rw [← show F t (f t) = F t (g t) from u j]; exact m t j)
    rcases X with X|X <;> rcases Y with Y|Y
    · exact X.trans Y.symm
    · exact ((m a i).distinct ((X i).symm.trans (k.trans (Y i)))).elim
    · exact ((m a i).distinct ((Y i).symm.trans (k.symm.trans (X i)))).elim
    exact X.trans Y.symm

@[expose] public def tree (f : ℂ → ℂ) (U : Set ℂ) := {z | ∃ n, Ends f U n z}

public structure Track (F : ℂ → ℂ → ℂ) (J : ℂ → Set ℂ) (c : ℂ) (R B : ℝ)
    (G : ℂ → ℂ → ℂ) : Prop where
  bounded : BoundedHolomorphicMotion c R (tree (F c) (J c)) B G
  follows : ∀ x n, Ends (F c) (J c) n x → Label F J c R n (fun t ↦ G t x)

public theorem Panel.track (s : Panel F J L c R) (e : Clear F J c R) :
    ∃ (G : ℂ → ℂ → ℂ) (B : ℝ), Track F J c R B G := by
  have u := mem_ball_self (x:=c) s.pos
  have m (x) (i : x ∈ tree (F c) (J c)) : ∃ f : ℂ → ℂ, f c = x ∧
      ∀ n, Ends (F c) (J c) n x → Label F J c R n f := by
    obtain ⟨n,k⟩ := i
    obtain ⟨f,p,r⟩ := s.label e u k
    exact ⟨f,r,fun _ t ↦ (k.depth t (e _ u)) ▸ p⟩
  choose! H v j using m
  obtain ⟨A,p,b⟩ := s.bound
  refine ⟨fun t x ↦ H x t,A,⟨⟨s.pos,v,?_,?_⟩,p,?_⟩,fun x n l ↦ j x ⟨n,l⟩ n l⟩
  · rintro x ⟨n,l⟩
    exact (j x ⟨n,l⟩ n l).analytic
  · rintro t i x ⟨n,l⟩ y ⟨m,k⟩ r
    change H x t = H y t at r
    have a := j x ⟨n,l⟩ n l
    have b := j y ⟨m,k⟩ m k
    have h := a.lands t i
    rw [r] at h
    have d := h.depth (b.lands t i) (e t i)
    subst m
    exact (v x ⟨n,l⟩).symm.trans ((label_eq s e a b i r u).trans (v y ⟨n,k⟩))
  rintro t i x ⟨n,l⟩
  exact b t i (H x t) ((j x ⟨n,l⟩ n l).lands t i).mem

public lemma Track.equation (v : Track F J c R B G) (s : Panel F J L c R)
    (e : Clear F J c R) (t : Ends (F c) (J c) (n+1) z) (i : a ∈ ball c R) :
    F a (G a z) = G a (F c z) := by
  have u := mem_ball_self (x:=c) s.pos
  have b := v.bounded.base
  exact label_eq s e ((v.follows _ _ t).parent s) (v.follows _ _ t.parent) u
    (by simp only [b z ⟨_,t⟩,b _ ⟨_,t.parent⟩]) i

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
