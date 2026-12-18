module

public import MandelbrotArea.SeparatedMarks
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Selecting the earliest mark in a group without separated pairs
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

/-- A marked postimage at the base parameter, without a center-free disk. -/
public structure IsolatedGroup (a : ℂ) (g : ℂ → ℂ) (j n : ℕ) : Prop where
  index : j < n
  earlier : ∀ i < j, 10^190 * dist (post g j a) a ≤ dist (post g i a) a
  split : ∀ i < n, 10^190 * dist (post g i a) (post g j a) ≤ dist (post g j a) a ∨
    10^190 * dist (post g j a) a ≤ dist (post g i a) a

namespace Based
variable (h : Based a R n g)
include h

public lemma first_group (l : i < n)
    (lo : ∀ k < n, dist (post g i a) a ≤ dist (post g k a) a)
    (close : ∀ k < n, dist (post g k a) a ≤ 10^200*dist (post g i a) a →
      10^200*dist (post g i a) (post g k a) ≤ dist (post g i a) a) :
    ∃ j, IsolatedGroup a g j n := by
  classical
  have q := dist_pos.mpr (h.off l _ (mem_ball_self h.pos))
  have e : ∃ k, k < n ∧ dist (post g k a) a ≤ 10^200*dist (post g i a) a :=
    ⟨i,l,by linarith only [q]⟩
  obtain ⟨m,w⟩ := Nat.find_spec e
  let j := Nat.find e
  have d := lo j m
  have b := close j m w
  have p (k : ℕ) (v : 10^200*dist (post g i a) a < dist (post g k a) a) :
      10^190 * dist (post g j a) a ≤ dist (post g k a) a := by
    linarith only [v,b,q,dist_triangle_left (post g j a) a (post g i a)]
  refine ⟨j,m,fun k t ↦ p k ?_,fun k t ↦ ?_⟩
  · exact lt_of_not_ge (fun u ↦ Nat.find_min e t ⟨t.trans m,u⟩)
  · rcases le_or_gt (dist (post g k a) a) (10^200*dist (post g i a) a) with r|r
    · exact .inl (by linarith only [q,d,b,close _ t r,
        dist_triangle_left (post g k a) (post g j a) (post g i a)])
    exact .inr (p _ r)

public lemma choice (o : 0 < n) :
    (∃ j, IsolatedGroup a g j n) ∨
      (∀ x ∈ ball a (innerRadius R), ∀ k < n,
        8*dist x (g x) < dist (g x) (post g k x)) := by
  obtain ⟨i,m,b⟩ := (Finset.range n).exists_min_image (fun i ↦ dist (post g i a) a)
    ⟨0,Finset.mem_range.mpr o⟩
  have u := Finset.mem_range.mp m
  have t (j) (l : j < n) := b j (Finset.mem_range.mpr l)
  by_cases v : ∀ j < n, dist (post g j a) a ≤ 10^200*dist (post g i a) a →
      10^200*dist (post g i a) (post g j a) ≤ dist (post g i a) a
  · exact .inl (h.first_group u t v)
  push Not at v
  obtain ⟨j,l,k,y⟩ := v
  right
  intro x e w q
  have s := h.pair u l y.le k e
  by_cases z : i = w
  · subst w
    linarith only [s,dist_nonneg (x:=x) (y:=g x)]
  have r := Preimages.factor h.pos (h.compare u q z) (h.sep q) le_rfl (by
    rw [h.base,one_mul]; exact t _ q) (ball_subset_ball (inner_le h.pos) e)
  rw [dist_comm (post g i x),dist_comm (post g w x)] at r
  linarith only [r,s,dist_nonneg (x:=x) (y:=g x)]

end Based

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
