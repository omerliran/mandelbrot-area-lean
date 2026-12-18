module

public import MandelbrotArea.FoldOpen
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
The chart degree counts just the earlier returns in the relevant connected pullbacks.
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

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

@[expose] public def Encounter (c z : ℂ) (n : ℕ) (R : ℝ) (i : ℕ) : Prop :=
  i < n ∧ ∃ U : Set ℂ, IsPreconnected U ∧ c ∈ U ∧
    (quad c)^[n-i] z ∈ U ∧ MapsTo ((quad c)^[i]) U (ball 0 R)

public lemma Encounter.early (h : Encounter c z n R i) :
    i < n ∧ ‖critical i c‖ < R := by
  obtain ⟨p,U,_,a,_,e⟩ := h
  exact ⟨p,by rw [critical_eq]; exact mem_ball_zero_iff.mp (e a)⟩

public lemma Encounter.next (h : Encounter c (quad c z) n R i) :
    Encounter c z (n+1) R i := by
  obtain ⟨l,U,p,a,m,k⟩ := h
  refine ⟨by omega,U,p,a,?_,k⟩
  rwa [show n+1-i = n-i+1 by omega,iterate_succ_apply]

public lemma occurrence (s : Chart c (quad c z) n R m g) (h : c ∈ g '' disk) :
    Encounter c z (n+1) R n := by
  refine ⟨Nat.lt_succ_self _,g '' disk,(convex_ball _ _).isPreconnected.image g
    s.ana.continuousOn,h,⟨0,Charts.center_mem,by rw [s.base,show n+1-n = 1 by omega,iterate_one]⟩,?_⟩
  rintro _ ⟨x,p,rfl⟩
  exact mem_ball_zero_iff.mpr (s.maps x p)

public theorem chart (h : ‖(quad c)^[n] z‖ < R) :
    ∃ J : Finset ℕ, (∀ i ∈ J, Encounter c z n R i) ∧ ∃ g, Chart c z n R J.card g := by
  classical
  induction n generalizing z with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    rw [Finset.card_empty]
    exact start c h
  | succ n ih =>
    rw [iterate_succ_apply] at h
    obtain ⟨J,k,g,s⟩ := ih h
    by_cases e : c ∈ g '' disk
    · refine ⟨insert n J,?_,?_⟩
      · intro i l
        rcases Finset.mem_insert.mp l with rfl|m
        · exact occurrence s e
        exact (k i m).next
      rw [Finset.card_insert_of_notMem (fun u ↦ (Nat.lt_irrefl _ (k n u).1))]
      exact s.branched e
    exact ⟨J,fun i m ↦ (k i m).next,s.ordinary e⟩

@[expose] public def Sparse (c : ℂ) (n : ℕ) (R : ℝ) (m : ℕ) : Prop :=
  ∀ J : Finset ℕ, (∀ i ∈ J, Encounter c c n R i) → J.card ≤ m

public lemma sparse_of_visits (h : ∀ J : Finset ℕ,
    (∀ i ∈ J, i < n ∧ ‖critical i c‖ < R) → J.card ≤ m) : Sparse c n R m :=
  fun J b ↦ h J (fun i e ↦ (b i e).early)

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
