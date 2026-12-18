module

public import MandelbrotArea.ContactPropagation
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
A lower bound at the base for a holomorphic function with controlled preimages of zero and one.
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

@[expose] public def push (n : ℕ) : ℕ → ℝ
  | 0 => 2
  | j+1 => 2*lift (push n j) n

public lemma push_one (n j : ℕ) : 1 ≤ push n j := by
  induction j with
  | zero => rw [push]; norm_num
  | succ j ih => rw [push]; linarith only [lift_one ih n]

public theorem FewHits.lower (q : ℕ) (L : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a x : ℂ} {R D r : ℝ} {f : ℂ → ℂ},
    FewHits f a R q → Omits f a (2*D) → 0 < D → r + 5*D ≤ R → r ≤ D*L →
    x ∈ closedBall a r → f x = 1 → 1 ≤ K*‖f a‖ := by
  obtain ⟨n,net⟩ := capacity 3 (safe_pos (margin_pos q))
  refine ⟨cost 2 (push n (count 0 L)),cost_one (push_one _ _) _,?_⟩
  intro a x R D r f h u p s t y e
  have l := mem_closedBall.mp y
  have b : a ∈ closedBall a r := mem_closedBall_self (dist_nonneg.trans l)
  have k : dist x a ≤ D*span 0 (count 0 L) :=
    (l.trans t).trans (mul_le_mul_of_nonneg_left (count_spec 0 L) p.le)
  have step' (j : ℕ) (z : ℂ) (w : z ∈ closedBall a r) (v : ℂ)
      (_ : v ∈ closedBall a r) (d : dist v z ≤ D*step (0+j))
      (m : ∃ t ∈ closedBall z D, 1 < push n j * ‖f t‖) :
      ∃ t ∈ closedBall v D, 1 < push n (j+1) * ‖f t‖ := by
    obtain ⟨t,e,q⟩ := m
    rw [push]
    apply h.reach net p (push_one _ _) q
    · linarith only [d,dist_triangle_right v t z,mem_closedBall.mp e,
        mul_lt_mul_of_pos_left (step_small (0+j)) p,p]
    linarith only [dist_triangle t z a,mem_closedBall.mp e,mem_closedBall.mp w,s]
  obtain ⟨v,w,y⟩ := travel (P:= fun j z ↦ ∃ t ∈ closedBall z D, 1 < push n j * ‖f t‖)
    (convex_closedBall a r) y p ⟨x,mem_closedBall_self p.le,by rw [push,e,norm_one]; norm_num⟩
    step' b k
  have j : Core a (2*D) D D 2 := ⟨p,by linarith,by linarith⟩
  have m : 0 < ‖f v‖ := norm_pos_iff.mpr (u.nz _ (j.inside w))
  have z := j.apply w (mem_closedBall_self p.le) u.inv (push_one n (count 0 L))
    (by rw [norm_inv,inv_le_iff_one_le_mul₀ m]; exact y.le)
  rwa [norm_inv,inv_le_iff_one_le_mul₀
    (norm_pos_iff.mpr (u.nz _ (mem_ball_self (by positivity))))] at z

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
