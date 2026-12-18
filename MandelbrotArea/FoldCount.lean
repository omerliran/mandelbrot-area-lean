module

public import MandelbrotArea.FoldCluster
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
Counting centers by the branches with initial values in a given finite fiber.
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

public lemma from_list (s : Capacity L width q)
    (o : 0 < D) (v : r + D ≤ R) (k : r ≤ D*L) (p : 0 < r) (h : clear a R n)
    (b : ∀ {Y}, Pull a R n Y → ∀ x ∈ ball a r, Y x = x → Y a ∈ I) :
    Few a r n (I.card*q) := by
  classical
  have u := ball_subset_ball (x:=a) (by linarith : r ≤ R)
  have list (z : ℂ) : ∃ J : Finset ℂ, J.card ≤ q ∧
      ∀ Y, Pull a R n Y → Y a = z → ∀ x ∈ ball a r, Y x = x → x ∈ J := by
    by_cases w : (quad a)^[n] z = 0
    · have l : 0 < R := by linarith
      obtain ⟨g,t,e⟩ := moving h le_rfl w l
      obtain ⟨J,d,y⟩ := count_contacts s o v (by rwa [mul_comm]) h le_rfl t
      refine ⟨J,d,fun Y m j x k l' ↦ y _ k ?_⟩
      exact (t.unique m h le_rfl (mem_ball_self l) (e.trans j.symm) (u k)).trans l'
    refine ⟨∅,by simp,fun Y m j ↦ ?_⟩
    exact (w (by rw [← j]; exact m.ends _ (u (mem_ball_self p)))).elim
  choose J d y using list
  refine ⟨fun _ p ↦ h _ (u p),I.biUnion J,Finset.card_biUnion_le.trans ?_,?_⟩
  · simpa using Finset.sum_le_sum (s:=I) (fun z _ ↦ d z)
  intro x k t
  obtain ⟨Y,g,e⟩ := Punctures.extend h (u k) le_rfl ((critical_eq _ _).symm.trans t)
  exact Finset.mem_biUnion.mpr ⟨_,b g _ k e,y _ _ g rfl x k e⟩

public theorem few (L : ℝ) (m : ℕ) :
    ∃ C : ℝ, 1 < C ∧ ∃ q : ℕ, ∀ {a : ℂ} {R D r : ℝ} {n : ℕ},
    0 < D → 0 < r → r + 6*D ≤ R → r ≤ D*L →
    clear a R n → clear a (2*D) (n+1) →
    Sparse a n (C*‖critical n a‖) m → Few a r n q := by
  obtain ⟨K,v,j⟩ := locate L
  obtain ⟨q,s⟩ := capacity L width_pos
  refine ⟨scale K m,scale_large v m,2^m*q,?_⟩
  intro a R D r n o u l k h w e
  obtain ⟨y,p,I,d,f⟩ := cluster v (norm_pos_iff.mpr
    (w _ (mem_ball_self (by positivity)) n (Nat.lt_succ_self n))) e
  have t : Few a r n (I.card*q) :=
    from_list s o (by linarith : r+D ≤ R) k u h (fun m _ b e ↦
      f _ (m.ends _ (mem_ball_self (by linarith)))
        (j o l k h w m (ball_subset_closedBall b) e ⟨n,le_rfl,p⟩))
  obtain ⟨J,b,z⟩ := t.level
  exact ⟨t.free,J,b.trans (Nat.mul_le_mul_right _ d),z⟩

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
