module

public import MandelbrotArea.ContactBranch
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
Uniformly many contacts on each continued preimage branch.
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

@[expose] public def width := 1/Preimages.cost 1

public lemma width_pos : 0 < width := one_div_pos.mpr (one_pos.trans_le
  (Preimages.cost_large le_rfl))

public lemma count_contacts (s : Capacity K width q)
    (o : 0 < D) (v : r+D ≤ R) (b : r ≤ K*D) (h : clear a R n)
    (l : i ≤ n) (u : Pull a R i g) :
    ∃ I : Finset ℂ, I.card ≤ q ∧ ∀ x ∈ ball a r, g x = x → x ∈ I := by
  classical
  have y := ball_subset_ball (x:=a) (by linarith : r ≤ R)
  rcases l.eq_or_lt with m|m
  · subst i
    let U := {x ∈ ball a r | g x = x}
    have f : U.Finite := by
      apply ((gleason n).aroots ℂ).toFinset.finite_toSet.subset
      intro x e
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
        ⟨(gleason_monic _).1.ne_zero,by rw [gleason_eval]; exact zero u (y e.1) e.2⟩)
    have z (x) (j : x ∈ U) (t) (k : t ∈ U) (m : x ≠ t) :
        width*D ≤ dist x t := by
      have w : ball t D ⊆ ball a R := ball_subset_ball' (by
        linarith only [v,mem_ball.mp k.1])
      have d : Pull t D n g := ⟨u.ana.mono w,fun _ p ↦ u.ends _ (w p)⟩
      have r' := separate o (fun _ p ↦ h _ (w p)) d k.2 j.2 m
      rw [width,div_mul_eq_mul_div,one_mul,div_le_iff₀' (one_pos.trans_le
        (Preimages.cost_large le_rfl))]
      exact r'
    obtain ⟨I,e,d⟩ := s.list (a:=a) o (fun _ t ↦ (mem_ball.mp t.1).le.trans b) z f
    exact ⟨I,e,fun _ p t ↦ d _ ⟨p,t⟩⟩
  exact ⟨∅,by simp,fun x p t ↦ (u.ne h m _ (y p) t).elim⟩

public lemma ratio_hits (s : Capacity K width q) (o : 0 < D) (v : r+D ≤ R) (b : r ≤ K*D)
    (h : clear a R n) (l : i ≤ n) (u : Pull a R i g) (t : Pull a R n Y)
    (e : ∀ z ∈ ball a R, Y z ≠ g z) :
    FewHits (Graphs.relative id g Y) a r (q+q) := by
  have y := ball_subset_ball (x:=a) (by linarith : r ≤ R)
  obtain ⟨I,i₁,i₂⟩ := count_contacts s o v b h l u
  obtain ⟨J,j₁,j₂⟩ := count_contacts s o v b h le_rfl t
  have f (x) (p : x ∈ ball a r) := sub_ne_zero.mpr (e _ (y p))
  refine ⟨fun x p ↦ (analyticAt_id.sub (u.ana x (y p))).div
    ((t.ana x (y p)).sub (u.ana x (y p))) (f x p), I ∪ J,
    (Finset.card_union_le _ _).trans (Nat.add_le_add i₁ j₁),?_⟩
  intro z p k
  rw [Graphs.relative,id_eq] at k
  rw [Finset.mem_union]
  rcases k with l|l
  · exact .inl (i₂ _ p (sub_eq_zero.mp ((div_eq_zero_iff.mp l).resolve_right (f _ p))).symm)
  exact .inr (j₂ _ p (sub_left_inj.mp ((div_eq_one_iff_eq (f _ p)).mp l)).symm)

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
