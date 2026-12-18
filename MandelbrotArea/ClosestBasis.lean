module

public import MandelbrotArea.ZeroLabels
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
# A reference mark at the destination

Choose the closest precritical point different from the marked
branch. The normalization puts every other nonzero label outside
the open unit disk at the destination.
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

public theorem closest_basis (s : clear b R n) (p : c ∈ ball b R) (k : 0 < n)
    (h : Pull b R n g) :
    ∃ Y, Basis b R n g Y ∧ ∀ Z ∈ marks b R n g Y, Z ≠ 0 → 1 ≤ ‖Z c‖ := by
  have v := (zeros_finite c n).sdiff (t:={g c})
  have z : 0 ∈ zeros c n \ {g c} :=
    ⟨⟨0,Nat.zero_le _,rfl⟩,fun e ↦ (at_depth s p h).earlier k (Eq.symm e)⟩
  obtain ⟨y,m,u⟩ := v.toFinset.exists_min_image (fun y ↦ ‖y-g c‖) ⟨0,v.mem_toFinset.mpr z⟩
  obtain ⟨⟨i,l,e⟩,w⟩ := v.mem_toFinset.mp m
  obtain ⟨Y,t,rfl⟩ := Punctures.extend s p l e
  have d : Basis b R n g Y :=
    ⟨s,h,⟨i,l,t⟩,fun _ a r ↦ w ((agreement s a l le_rfl t h r).2 p)⟩
  refine ⟨Y,d,fun Z a r ↦ ?_⟩
  have j : Z c ≠ 0 := d.frame.distinct a d.zero r _ p
  have f := u _ (v.mem_toFinset.mpr (show g c + (Y c-g c)*Z c ∈ zeros c n \ {g c} from
    ⟨d.actual p a,fun q ↦ mul_ne_zero (d.sub p) j (add_left_cancel (q.trans (add_zero _).symm))⟩))
  change ‖Y c-g c‖ ≤ ‖g c+(Y c-g c)*Z c-g c‖ at f
  rw [add_sub_cancel_left,norm_mul] at f
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (norm_pos_iff.mpr (d.sub p))

public structure Single (b a : ℂ) (R : ℝ) (n : ℕ) : Prop where
  mem : a ∈ ball b R
  free : clear b R n
  root : critical n a = 0
  only : ∀ z ∈ ball b R, critical n z = 0 → z = a

public lemma Single.lift (h : Single b a R n) :
    ∃ g, Pull b R n g ∧ g a = a := by
  apply Punctures.extend h.free h.mem le_rfl
  rw [← critical_eq,h.root]

public lemma Single.other (d : Single b a R n) (h : Basis b R n g Y) (e : g a = a)
    (u : Z ∈ marks b R n g Y) (v : Z ≠ 0) (p : x ∈ ball b R) :
    coord g Y id x ≠ Z x := by
  intro t
  have o := h.actual p u
  rw [← t,coord,id_eq,mul_div_cancel₀ _ (h.sub p),add_sub_cancel] at o
  obtain ⟨i,l,y⟩ := o
  rw [← critical_eq] at y
  rcases l.eq_or_lt with j|j
  · subst i
    rw [d.only _ p y,coord,id_eq,e,sub_self,zero_div] at t
    exact h.frame.distinct u h.zero v _ d.mem t.symm
  exact d.free _ p _ j y

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
