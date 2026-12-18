module

public import MandelbrotArea.ShapeEntry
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
Every fixed attracting parameter transfers with its exact period multiplied
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

namespace Entry
variable (h : Entry (project H x) z k n r ε) (b : Blocks H (max k n) 4 ε)
  (p : ‖project H x‖ ≤ 4)
include h b p

public lemma phase_size (u : y ∈ closedBall z r) (j : ℕ) (g : j ≤ k) :
    ‖scaledMap H x j y‖ ≤ 4 := by
  have a : ‖y‖ ≤ 4 := le_trans (h.stays _ u 0 (Nat.zero_le _)) (by norm_num)
  apply (norm_le_norm_sub_add _ ((quad (project H x))^[j] y)).trans
  linarith only [h.stays _ u j g,b.accuracy p a (g.trans (le_max_left k n)),h.small]

public lemma fixed_trap (u : y ∈ closedBall z r) :
    dist (scaledMap H x k y) z ≤ r-2*ε := by
  have a : ‖y‖ ≤ 4 := le_trans (h.stays _ u 0 (Nat.zero_le _)) (by norm_num)
  have d := b.accuracy p a (le_max_left k n)
  rw [← dist_eq_norm] at d
  exact (dist_triangle _ ((quad (project H x))^[k] y) _).trans
    (by linarith only [h.trap _ u,d])

public lemma transferred : x ∈ layer (period H*k) := by
  have u := mem_closedBall_self (x:=z) h.radius.le
  have f : ‖z‖ ≤ 4 := le_trans (h.stays _ u 0 (Nat.zero_le _)) (by norm_num)
  have a := b.accuracy p f (le_max_left k n)
  rw [h.fixed,← dist_eq_norm] at a
  obtain ⟨y,v,e,t⟩ := stable_fixed h.radius h.accuracy
    (fun w _ ↦ iterate_analytic H (b.regular _ p) k w)
    (fun _ ↦ h.fixed_trap b p) a
  have c : Blocks H k 4 ε := ⟨b.regular,
    fun x l z r i q ↦ b.approx x l z r i (q.trans (le_max_left _ _)),
    fun x l z r j q ↦ b.avoid x l z r j (q.trans_le (le_max_left _ _))⟩
  exact c.cycle p (le_trans (h.stays _ (ball_subset_closedBall v) 0 (Nat.zero_le _))
    (by norm_num)) h.period_pos e t (h.earlier _ (ball_subset_closedBall v))

public lemma entered (i : ℕ) :
    sample H (k*i+n) x ∈ closedBall z r := by
  induction i with
  | zero =>
    rw [mul_zero,zero_add,mem_closedBall]
    have d := b.approx x p 0 (show ‖phase H x 0‖ ≤ 4 by simp [phase]) _ (le_max_right k n)
    rw [show phase H x 0 = 0 from mul_zero _,← dist_eq_norm] at d
    exact (dist_triangle _ ((quad (project H x))^[n] 0) _).trans
      (by unfold sample; linarith only [d,h.enters])
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm (k*i),add_assoc,← iterate_sample (show scale H x ≠ 0 from
      b.regular _ p),mem_closedBall]
    exact (h.fixed_trap b p ih).trans (by linarith only [h.accuracy])

public theorem bounded (m : project H x ∈ M) : x ∈ boundedReturns H := by
  refine ⟨p,?_⟩
  intro i
  rcases le_total i n with a|a
  · have d := b.approx x p 0 (show ‖phase H x 0‖ ≤ 4 by simp [phase]) i
      (a.trans (le_max_right _ _))
    rw [show phase H x 0 = 0 from mul_zero _] at d
    have h₁ : ‖(quad (project H x))^[i] 0‖ ≤ 2 := by
      cases i with
      | zero => norm_num
      | succ j => rw [zero_start]; exact critical_bound m _
    unfold sample
    exact (norm_le_norm_sub_add _ ((quad (project H x))^[i] 0)).trans
      (by linarith only [d,h₁,h.small])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' a
  have e := h.phase_size b p (h.entered b p (j/k)) (j%k) (Nat.mod_lt j h.period_pos).le
  rwa [iterate_sample (show scale H x ≠ 0 from b.regular _ p),← add_assoc,Nat.mod_add_div] at e

end Entry

public theorem transfer (u : a ∈ layer k) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → a ∈ slice H k := by
  obtain ⟨z,n,r,ε,h⟩ := entry u
  obtain ⟨B,p,m⟩ := blocks (show (0:ℝ) < 4 by norm_num) (max k n) h.accuracy
  refine ⟨B,p,?_⟩
  intro H R v l
  have j : project H (lift H a) ∈ M := by
    rw [project_lift]
    exact test_subset k u.1
  have g : Entry (project H (lift H a)) z k n r ε := by rwa [project_lift]
  have d : ‖project H (lift H a)‖ ≤ 4 := le_trans (critical_bound j 0) (by norm_num)
  exact ⟨g.bounded (m v l) d j,g.transferred (m v l) d⟩

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
