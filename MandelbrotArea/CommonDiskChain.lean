module

public import MandelbrotArea.CommonDiskLabel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
/-!
# Germ agreement for independently chosen analytic neighborhoods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Corridor
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}

/-- A vertical germ can be represented in any buffer carrying its
marked invariant set. -/
@[expose] public def Germ (P : ℂ × ℂ → ℂ → ℂ) (X : Set ℂ) (a : ℂ)
    (f : ℂ → ℂ) : Prop :=
  ∃ W, IsOpen W ∧ Buffer (fun t ↦ P (a,t)) 0 W ∧ filled (P (a,0)) W = X ∧
    Marks (fun t ↦ P (a,t)) 0 W f

public lemma Germ.same (u : Germ P X a f) (v : Germ P X a g) :
    Overlap.Same f g M := by
  obtain ⟨_,o,d,e,i⟩ := u
  obtain ⟨_,y,k,j,l⟩ := v
  exact Collar.same d k o y (e.trans j.symm) (fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl) i l

public lemma Labels.axis (s : Region P D W T) (l : Labels P W T J (ball (a,0) r))
    (p : 0 < r) (k : ball (a,0) r ⊆ D)
    (m : ∀ b, (b,0) ∈ D → Mark P W (L b) w b) :
    Axis J (ball a r) (ball 0 r) M 0 w ∧ ∀ b ∈ ball a r, Germ P (L b) b (J b) := by
  have h (b) (t : b ∈ ball a r) : (b,(0:ℂ)) ∈ ball (a,0) r := by
    rw [← ball_prod_same]
    exact ⟨t,mem_ball_self p⟩
  have e (b) (t : b ∈ ball a r) : J b 0 = w ∧ w ∈ M := by
    obtain ⟨A,d⟩ := l.chart (b,0) (h _ t)
    have i := m _ (k (h _ t))
    have j := enlarge d inter_subset_left (s.filled_eq _)
    have u := i.value _ _ j
    exact ⟨u,u ▸ j.critical.mpr (i.exact_set.symm ▸ i.fixed)⟩
  refine ⟨⟨l.surface s p k,mem_ball_self p,(e _ (mem_ball_self p)).2,
    fun _ t ↦ (e _ t).1⟩,?_⟩
  exact fun b i ↦ ⟨W,s.buffer,s.slice (k (h b i)),(m _ (k (h b i))).exact_set,
    l.marks s i⟩

/-- Select representatives independently. Two choices may disagree off
the connected locus without affecting the argument. -/
public theorem Track.chain (h : Track P L w S) (c : IsPreconnected S)
    (d : Regularity) :
    ∃ F : ℂ → ℂ → ℂ, Overlap.Chain F S M w ∧ ∀ a ∈ S, Germ P (L a) a (F a) := by
  have A (a) (i : a ∈ S) : ∃ (r : ℝ) (J : ℂ → ℂ → ℂ), 0 < r ∧
      Axis J (ball a r) (ball 0 r) M 0 w ∧ ∀ b ∈ ball a r, Germ P (L b) b (J b) := by
    obtain ⟨D,W,T,p,u,v⟩ := h _ i
    have m := v a p
    obtain ⟨r,J,t,g,l⟩ := d u a p (m.exact_set.symm ▸ m.fixed)
    exact ⟨r,J,t,l.axis u t g v⟩
  have B (a) : ∃ f, (∃ g, Germ P (L a) a g) → Germ P (L a) a f := by
    by_cases e : ∃ g, Germ P (L a) a g
    · exact ⟨_,fun _ ↦ e.choose_spec⟩
    exact ⟨id,fun t ↦ (e t).elim⟩
  choose F u using B
  refine ⟨F,⟨c,?_⟩,?_⟩
  · intro a i
    obtain ⟨r,J,p,g,v⟩ := A _ i
    exact ⟨J,_,_,mem_ball_self p,g,(convex_ball _ _).isPreconnected,
      fun b t ↦ (u b ⟨_,v b t⟩).same (v b t)⟩
  intro a i
  obtain ⟨r,J,p,_,v⟩ := A _ i
  exact u _ ⟨_,v a (mem_ball_self p)⟩

end Corridor
end
end MandelbrotArea.Periods.Parapuzzle
