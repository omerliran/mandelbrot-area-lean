module

public import MandelbrotArea.SurgeryPrefixPackingFibers
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Counting the parameters on the full-depth branches in a finite list
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PrefixPacking

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open Gap.PhaseTube

public lemma through (u : Pull c R (i+j) g) :
    Pull c R j (fun z ↦ (quad z)^[i] (g z)) := by
  refine ⟨Rescaling.analytic_iterates analyticOnNhd_id u.ana i,?_⟩
  intro z t
  rw [← iterate_add_apply,add_comm j]
  exact u.ends _ t

public lemma lists (k : Capacity H Contacts.width q) (p : 0 < r)
    (v : Punctures.Core c R r D H) (f : Schottky.clear c R m)
    (I : Finset ℂ) :
    ∃ J : Finset ℂ, J.card ≤ I.card*q ∧ ∀ Y, Pull c R m Y → Y c ∈ I →
      ∀ x ∈ ball c r, Y x = x → x ∈ J := by
  have o : 0 < R := by linarith only [p,v.room,v.pos]
  have list (z : ℂ) : ∃ J : Finset ℂ, J.card ≤ q ∧
      ∀ Y, Pull c R m Y → Y c = z → ∀ x ∈ ball c r, Y x = x → x ∈ J := by
    by_cases w : (quad c)^[m] z = 0
    · obtain ⟨g,t,e⟩ := Schottky.moving f le_rfl w o
      obtain ⟨J,d,y⟩ := count_contacts (r:=r) k v.pos (by linarith only [v.room])
        (by linarith only [v.scale,p]) f le_rfl t
      refine ⟨J,d,fun Y m j x k l ↦ y _ k ?_⟩
      exact (t.unique m f le_rfl (mem_ball_self o) (e.trans j.symm)
        (v.inside (ball_subset_closedBall k))).trans l
    refine ⟨∅,by simp,fun Y m j ↦ ?_⟩
    exact (w (by rw [← j]; exact m.ends _ (mem_ball_self o))).elim
  choose J d y using list
  refine ⟨I.biUnion J,Finset.card_biUnion_le.trans ?_,?_⟩
  · simpa using Finset.sum_le_sum (s:=I) (fun z _ ↦ d z)
  exact fun Y t j x u w ↦ Finset.mem_biUnion.mpr ⟨_,j,y _ Y t rfl x u w⟩

public theorem count (H : ℝ) (b : 1 ≤ B) :
    ∃ q : ℕ, ∀ {c : ℂ} {i j : ℕ} {R r D : ℝ} {W : ℂ → ℂ}, c ∉ attracting →
      Gap.Shielded c i B → 0 < j → 0 < r → Punctures.Core c R r D H →
      Schottky.clear c R (i+j) → Pull c R j W → FewContacts c r (critical i) W q := by
  obtain ⟨q,u⟩ := fibers H b
  obtain ⟨l,g⟩ := Contacts.capacity H Contacts.width_pos
  refine ⟨q*l,?_⟩
  intro c i j R r D W s h t p v f G
  obtain ⟨I,k,w⟩ := u s h (by omega : i < i+j) p v f (W c)
  obtain ⟨J,e,y⟩ := lists g p v f I
  refine ⟨J,e.trans (Nat.mul_le_mul_right _ k),?_⟩
  intro x a z
  have d := v.inside (ball_subset_closedBall a)
  have E : (quad x)^[i+j] x = 0 := by
    rw [← critical_eq,← critical_split,z]
    exact G.ends _ d
  obtain ⟨Y,F,U⟩ := Punctures.extend f d le_rfl E
  refine y Y F (w _ ⟨Y,F,rfl,x,a,U⟩ ?_) _ a U
  exact (through F).unique G f (by omega) d (by rw [U,← critical_eq,z])
    (v.inside (mem_closedBall_self p.le))

end PrefixPacking

end
end MandelbrotArea.Periods.Surgery
