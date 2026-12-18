module

public import MandelbrotArea.ContactCircles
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
A uniform omitted-value estimate on connected sets using separated modulus levels.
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
variable {h F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

@[expose] public def lift (B : ℝ) : ℕ → ℝ
  | 0 => B
  | k+1 => 4*(lift B k)^2

public lemma lift_one (v : 1 ≤ B) (n : ℕ) : 1 ≤ lift B n := by
  induction n with
  | zero => exact v
  | succ n ih => rw [lift]; nlinarith only [ih]

public lemma lift_mono (v : 1 ≤ B) : Monotone (lift B) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [lift]
  nlinarith only [lift_one v i]

public theorem connected (s : Capacity K (safe ε) n) (o : 0 < ε) (p : 0 < D)
    (h : IsPreconnected U) (k : ∀ x ∈ U, dist x a ≤ K*D)
    (b : ∀ x ∈ U, Omits f x (ε*D))
    (u : x ∈ U) (t : y ∈ U) (v : 1 ≤ B) (w : ‖f x‖ ≤ B) :
    ‖f y‖ ≤ lift B n := by
  have l := mul_pos o p
  have m : ContinuousOn (fun z ↦ ‖f z‖) U :=
    ContinuousOn.norm (fun z e ↦ ((b z e).ana z (mem_ball_self l)).continuousAt.continuousWithinAt)
  by_contra! r
  have d (i : Fin (n+1)) : ∃ z ∈ U, ‖f z‖ = lift B i.val :=
    h.intermediate_value u t m ⟨w.trans (lift_mono v (Nat.zero_le _)),
      (lift_mono v (Nat.le_of_lt_succ i.isLt)).trans r.le⟩
  choose g j e using d
  have z (i q : Fin (n+1)) (a : i < q) : safe ε * D ≤ dist (g q) (g i) := by
    by_contra! t
    have b := b (g i) (j i)
    have c : g q ∈ ball (g i) (safe (ε*D)) := by
      rw [mem_ball,safe]
      unfold safe at t
      linarith only [t]
    have y := omitted_bound b.ana l b.nz b.ne (lift_one v i.val) (e i).le c
    rw [e] at y
    have f := lift_mono v (show i.val+1 ≤ q.val from a)
    rw [lift] at f
    nlinarith only [lift_one v i.val,y,f]
  have q := s g p (fun i ↦ k _ (j i)) (by
    intro i j w
    exact (lt_or_gt_of_ne w).elim (fun l ↦ (z i j l).trans_eq (dist_comm _ _)) (fun l ↦ z j i l))
  rw [Fintype.card_fin] at q
  exact Nat.not_succ_le_self _ q

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
