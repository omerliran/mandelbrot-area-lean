module

public import MandelbrotArea.FoldSpacing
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
# Univalence with finitely many exceptional factors

An uncontrolled stage loses only a fixed factor in radius. The
number of ordinary stages has no effect on the bound.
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

open Preimages

@[expose] public def Small (c : ℂ) (i : ℕ) (R : ℝ) :=
  ∀ x ∈ ball c R, ‖(quad c)^[i] x‖ ≤ 3*‖critical i c‖

public lemma Small.restrict (h : Small c i R) (k : r ≤ R) : Small c i r :=
  fun _ t ↦ h _ (ball_subset_ball k t)

/-- A branch omitting zero can expand by at most a factor two on the eighth disk. -/
public lemma smaller (u : InjOn f (ball c R)) (a : AnalyticOnNhd ℂ f (ball c R))
    (v : ∀ x ∈ ball c R, f x ≠ 0) (s : z ∈ ball c (R/8)) :
    ‖f z‖ ≤ 2*‖f c‖ := by
  have l : R * ‖deriv f c‖ / 4 ≤ ‖f c‖ := by
    by_contra! b
    obtain ⟨y,t,h⟩ := koebe_quarter' a u (show (0:ℂ) ∈ ball (f c) _ by
      rwa [mem_ball,dist_zero_left])
    exact v y t h
  have e : 8*dist z c < R := by linarith only [mem_ball.mp s]
  have k := (physical_growth a u e).1
  linarith only [l,k,norm_sub_norm_le (f z) (f c),dist_eq_norm (f z) (f c),
    mul_le_mul_of_nonneg_right e.le (norm_nonneg (deriv f c))]

public lemma recover (p : 0 < R) (w : ∀ j ≤ i, ∀ x ∈ ball c R, (quad c)^[j] x ≠ 0)
    (h : ∀ j < i, Small c j R) : Small c i (R/96) := by
  have b : InjOn ((quad c)^[i]) (ball c (R/(4*3))) := by
    apply inject_of_moduli p (by norm_num : (1:ℝ) ≤ 3)
    · intro j t
      exact w j t.le _ (mem_ball_self p)
    intro j t x s
    rw [← critical_eq]
    exact h _ t _ s
  intro x s
  have g := smaller b ((iterate_entire c i).mono (subset_univ _))
    (fun y t ↦ w i le_rfl y (ball_subset_ball (by linarith : R/(4*3) ≤ R) t))
    (show x ∈ ball c (R/(4*3)/8) from by convert s using 2; ring)
  rw [← critical_eq] at g
  linarith only [g,norm_nonneg (critical i c)]

/-- Count only the steps for which the modulus bound actually fails. -/
public theorem amortize (p : 0 < R)
    (w : ∀ j < i, ∀ x ∈ ball c R, (quad c)^[j] x ≠ 0)
    (h : ∀ J : Finset ℕ, (∀ j ∈ J, j < i ∧ ¬Small c j R) → J.card ≤ k) :
    ∀ j < i, Small c j (R/96^k) := by
  induction i generalizing k with
  | zero => intro j l; omega
  | succ i ih =>
    have b : R/96^k ≤ R := div_le_self p.le (one_le_pow₀ (by norm_num))
    by_cases s : Small c i R
    · intro j l
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|rfl
      · exact ih (fun _ u ↦ w _ (by omega)) (fun J a ↦ h J (fun y m ↦
          ⟨(a _ m).1.trans (Nat.lt_succ_self _),(a _ m).2⟩)) j t
      exact s.restrict b
    have a (J : Finset ℕ) (t : ∀ j ∈ J, j < i ∧ ¬Small c j R) : J.card + 1 ≤ k := by
      rw [← Finset.card_insert_of_notMem (show i ∉ J from fun m ↦ (t i m).1.false)]
      apply h
      intro j m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨Nat.lt_succ_self _,s⟩
      exact ⟨(t _ m).1.trans (Nat.lt_succ_self _),(t _ m).2⟩
    obtain _|k := k
    · have := a ∅ (by simp)
      omega
    have e := ih (k:=k) (fun _ u ↦ w _ (by omega))
      (fun J t ↦ Nat.le_of_succ_le_succ (a J t))
    rw [pow_succ,← div_div]
    intro j l
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|rfl
    · exact (e j t).restrict (div_le_self (by positivity) (by norm_num))
    exact recover (by positivity) (fun j t x m ↦ w j (by omega) x
      (ball_subset_ball (div_le_self p.le (one_le_pow₀ (by norm_num))) m)) e

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
