module

public import MandelbrotArea.SurgeryPrefixPackingLists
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
# Uniform count for the relation one iterate past the prefix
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

public theorem shift (p : 0 < δ) (b : 1 ≤ B) :
    ∃ q : ℕ, ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ},
      ReturnAt c a R δ B i j n W →
      ∃ r : ℝ, ReturnAt c a r (δ/2) B i j n W ∧
        FewContacts c r (follow W) (critical (i+1)) q := by
  obtain ⟨q,g⟩ := count (2*(1+2/δ)) b
  refine ⟨q+q,?_⟩
  intro c a R i j n W u
  let r := dist a c + δ/2*dist a c
  have E : 0 < r := by have := u.positive;unfold r;positivity
  have k := u.core p
  have d : Gap.Shielded c i B := fun l h y e ↦ u.scale y ⟨l,h.trans u.initial,e⟩
  have h : Schottky.clear c R (i+(j+1)) := by
    rw [show i+(j+1)=i+1+j by omega]
    exact u.first
  have o : Pull c R (j+1) (-W) := by
    refine ⟨u.branch.ana.neg,?_⟩
    intro x y
    rw [iterate_succ_apply,Pi.neg_apply,quad,neg_sq]
    exact u.branch.forward.ends _ y
  obtain ⟨I,l,x⟩ := g u.outside d (Nat.succ_pos _) E k h u.branch
  obtain ⟨J,m,y⟩ := g u.outside d (Nat.succ_pos _) E k h o
  have S : ball c r ⊆ ball c R := fun _ t ↦ k.inside (ball_subset_closedBall t)
  refine ⟨r,⟨u.outside,E,fun _ t ↦ u.prior _ (S t),fun _ t ↦ u.first _ (S t),
    by unfold r;ring_nf;exact le_rfl,u.initial,u.final,u.scale,
    ⟨u.branch.ana.mono S,fun _ t ↦ u.branch.ends _ (S t)⟩,u.contact⟩,
    I ∪ J,(Finset.card_union_le _ _).trans (Nat.add_le_add l m),?_⟩
  intro z w t
  have Z : critical (i+1) z = quad z (critical i z) := by
    rw [critical_eq,critical_eq,iterate_succ_apply']
  rw [Z,ShiftBridge.follow,quad,quad,add_left_inj] at t
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t.symm with v|v
  · exact Finset.mem_union_left _ (x _ w v)
  exact Finset.mem_union_right _ (y _ w v)

end PrefixPacking

end
end MandelbrotArea.Periods.Surgery
