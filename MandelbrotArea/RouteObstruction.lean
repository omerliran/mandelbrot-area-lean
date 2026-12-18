module

public import MandelbrotArea.PathCoverage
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
# Exact obstruction to continuing a prescribed point of a precritical orbit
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

open Cluster

open Preimages
namespace Route

/-- A proper tail continues on the whole disk and meets the diagonal there.
The indices are the forward displacement and the remaining depth. -/
@[expose] public def Collision (c z : ℂ) (n : ℕ) (R : ℝ) :=
  ∃ (j i : ℕ) (g : ℂ → ℂ) (a : ℂ), 0 < j ∧ j+i=n ∧ Pull c R i g ∧
    g c = (quad c)^[j] z ∧ a ∈ ball c R ∧ g a = a

public theorem continue_or_collide (p : 0 < R) (e : (quad c)^[n] z = 0) :
    (∃ g, Pull c R n g ∧ g c = z) ∨ Collision c z n R := by
  induction n generalizing z with
  | zero =>
    exact .inl ⟨fun _ ↦ 0,⟨analyticOnNhd_const,fun _ _ ↦ rfl⟩,e.symm⟩
  | succ n ih =>
    rw [iterate_succ_apply] at e
    rcases ih e with ⟨g,k,w⟩|⟨j,i,g,a,l,d,k,t,u,h⟩
    · by_cases h : ∃ a ∈ ball c R, g a = a
      · obtain ⟨a,m,t⟩ := h
        exact .inr ⟨1,n,g,a,one_pos,by omega,k,w,m,t⟩
      push Not at h
      have f := k.ana.fun_sub analyticOnNhd_id
      have l (t) (ht : t ∈ ball c R) := sub_ne_zero.mpr (h t ht)
      obtain ⟨v,t,_,m⟩ := f.exists_root l (by decide : (2:ℕ) ≠ 0)
      have j := m c (mem_ball_self p)
      rw [w,quad,add_sub_cancel_right] at j
      left
      rcases eq_or_eq_neg_of_sq_eq_sq z (v c) j with b|b
      · exact ⟨v,k.down v t m,b.symm⟩
      exact ⟨-v,k.down (-v) t.neg (by simpa only [Pi.neg_apply,neg_sq] using m),b.symm⟩
    exact .inr ⟨j+1,i,g,a,by omega,by omega,k,by rw [iterate_succ_apply,t],u,h⟩

public lemma Collision.blocks (h : Collision c z n R) (p : 0 < R)
    (k : Pull c R n f) (e : f c = z) : False := by
  obtain ⟨j,i,g,a,l,rfl,v,t,m,w⟩ := h
  have b : j ≤ j+i := Nat.le_add_right _ _
  have q : Pull c R i (Rigidity.point f j) := by
    simpa only [Nat.add_sub_cancel_left] using Rigidity.marks k b
  have d : g c = Rigidity.point f j c := by rw [t,← e]; rfl
  have u : g a = Rigidity.point f j a :=
    identify (β:=id) (convex_ball c R).isPreconnected continuousOn_id
      q.ana.continuousOn (mapsTo_id _) v q.ends (mem_ball_self p) d _ m
  exact k.off_value l b m (u.symm.trans w)

public theorem continues_iff (p : 0 < R) (e : (quad c)^[n] z = 0) :
    (∃ g, Pull c R n g ∧ g c = z) ↔ ¬ Collision c z n R := by
  constructor
  · rintro ⟨g,h,t⟩ w
    exact w.blocks p h t
  exact fun k ↦ (continue_or_collide p e).resolve_right k

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
