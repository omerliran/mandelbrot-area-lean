module

public import MandelbrotArea.CenterDiskPair
public import MandelbrotArea.CenterDiskNodes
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
# Complete motion of each precritical label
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
@[expose] public def Clear (F : ℂ → ℂ → ℂ) (J : ℂ → Set ℂ) (c : ℂ) (R : ℝ) :=
  ∀ a ∈ ball c R, ∀ n, ¬ Ends (F a) (J a) (n+1) 0

public structure Label (F : ℂ → ℂ → ℂ) (J : ℂ → Set ℂ) (c : ℂ) (R : ℝ)
    (n : ℕ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (ball c R)
  lands : ∀ a ∈ ball c R, Ends (F a) (J a) n (f a)

public lemma Label.not_value (p : Label F J c R n f)
    (s : Panel F J L c R) (e : Clear F J c R) (i : a ∈ ball c R) :
    f a ≠ F a 0 := by
  intro h
  have v := p.lands _ i
  rw [h] at v
  exact e a i n (v.child (s.fiber a i).critical_mem)

public lemma Label.pair (p : Label F J c R n f)
    (s : Panel F J L c R) (e : Clear F J c R) :
    ∃ g h : ℂ → ℂ, Label F J c R (n+1) g ∧ Label F J c R (n+1) h ∧
      ∀ t ∈ ball c R, Duo (F t) (J t) (f t) (g t) (h t) := by
  obtain ⟨g,h,v,u,d⟩ := s.pair p.analytic
    (fun _ i ↦ (s.fiber _ i).inside (subset_closure (p.lands _ i).mem))
    (fun _ i ↦ p.not_value s e i)
  refine ⟨g,h,⟨v,fun t i ↦ ?_⟩,⟨u,fun t i ↦ ?_⟩,d⟩
  · apply Ends.child _ (d t i).left.1
    rw [(d t i).left.2];exact p.lands _ i
  apply Ends.child _ (d t i).right.1
  rw [(d t i).right.2];exact p.lands _ i

public lemma Label.parent (p : Label F J c R (n+1) f) (s : Panel F J L c R) :
    Label F J c R n (fun a ↦ F a (f a)) :=
  ⟨fun a i ↦ (s.joint _ i _ (p.lands _ i).mem).comp
    (f:=fun t ↦ (t,f t)) (analyticAt_id.prod (p.analytic a i)),fun _ i ↦ (p.lands _ i).parent⟩

public theorem Panel.label (s : Panel F J L c R) (e : Clear F J c R)
    (u : a ∈ ball c R) (k : Ends (F a) (J a) n z) :
    ∃ f : ℂ → ℂ, Label F J c R n f ∧ f a = z := by
  induction n generalizing z with
  | zero =>
    exact ⟨fun _ ↦ 0,⟨analyticOnNhd_const,fun t i ↦ ⟨fun j m ↦ by
      rw [Nat.eq_zero_of_le_zero m];exact (s.fiber t i).critical_mem,rfl⟩⟩,k.2.symm⟩
  | succ n ih =>
    obtain ⟨f,p,b⟩ := ih k.parent
    obtain ⟨g,h,j,l,m⟩ := p.pair s e
    exact ((m a u).exhaust (s.fiber a u) k.mem b.symm).elim
      (fun w ↦ ⟨g,j,w.symm⟩) (fun w ↦ ⟨h,l,w.symm⟩)

public lemma Label.select (p : Label F J c R (n+1) g) (s : Panel F J L c R)
    {u v : ℂ → ℂ} (l : Label F J c R (n+1) u) (r : Label F J c R (n+1) v)
    (h : ∀ t ∈ ball c R, Duo (F t) (J t) (F t (g t)) (u t) (v t)) :
    EqOn g u (ball c R) ∨ EqOn g v (ball c R) := by
  have j (t) (i : t ∈ ball c R) := (h _ i).exhaust (s.fiber _ i) (p.lands _ i).mem rfl
  have k := mem_ball_self (x:=c) s.pos
  rcases j c k with b|b
  · exact .inl (sheet l.analytic r.analytic p.analytic j k (b ▸ (h _ k).distinct))
  exact .inr (sheet r.analytic l.analytic p.analytic (fun _ i ↦ (j _ i).symm) k
    (by rw [b]; exact (h _ k).distinct.symm))

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
