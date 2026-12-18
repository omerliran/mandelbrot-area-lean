module

public import MandelbrotArea.MarkedBarrier
public import MandelbrotArea.ContactPaths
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
# Agreement of continuous and analytic inverse branches on a connected path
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

public theorem identify {α : Type*} [TopologicalSpace α] {V : Set α} {β Z : α → ℂ}
    {a : α} (k : IsPreconnected V) (b : ContinuousOn β V) (v : ContinuousOn Z V)
    (d : MapsTo β V (ball x R)) (t : Pull x R i g)
    (y : ∀ a ∈ V, (quad (β a))^[i] (Z a) = 0) (m : a ∈ V) (e : g (β a) = Z a) :
    ∀ u ∈ V, g (β u) = Z u := by
  induction i generalizing Z g with
  | zero => exact fun u r ↦ (t.ends _ (d r)).trans (y u r).symm
  | succ i ih =>
    let Y (a : α) := quad (β a) (Z a)
    have q : ContinuousOn Y V := (v.pow 2).add b
    have r := ih q t.forward (fun a p ↦ by
      unfold Y; rw [← iterate_succ_apply]; exact y _ p) (by simp [Y,e])
    have z0 {u} (m : u ∈ ball x R) : g u ≠ 0 :=
      t.simple_root (Nat.succ_pos _) m
    let F (a : α) := Z a / g (β a)
    have j : ContinuousOn F V := v.div (t.ana.continuousOn.comp b d)
      (fun _ p ↦ z0 (d p))
    have f : F '' V ⊆ ({1,-1} : Set ℂ) := by
      rintro _ ⟨a,h,rfl⟩
      have p : Z a ^ 2 = g (β a) ^ 2 := add_right_cancel (r a h).symm
      unfold F
      have z := z0 (d h)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp p with u|u
      · exact .inl ((div_eq_one_iff_eq z).mpr u)
      exact .inr (by simp [u,z])
    have u := connected_finite (k.image _ j) ((Set.finite_singleton (-1:ℂ)).insert 1 |>.subset f)
    intro s b'
    have h : F s = F a := u ⟨s,b',rfl⟩ ⟨a,m,rfl⟩
    have z : F a = 1 := (div_eq_one_iff_eq (z0 (d m))).mpr e.symm
    exact ((div_eq_one_iff_eq (z0 (d b'))).mp (h.trans z)).symm

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
