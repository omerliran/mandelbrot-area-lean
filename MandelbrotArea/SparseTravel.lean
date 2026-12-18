module

public import MandelbrotArea.SparseCircle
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
# Uniform propagation between any two points in the smaller disk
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

@[expose] public def grow (B : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 2*B
  | j+1 => 2*lift (grow B n j) n

public lemma grow_one (u : 1 ≤ B) (n j : ℕ) : 1 ≤ grow B n j := by
  induction j with
  | zero => rw [grow]; linarith
  | succ j ih => rw [grow]; linarith only [lift_one ih n]

public theorem FewHits.across (q : ℕ) (L : ℝ) (u : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a x y : ℂ} {R D r : ℝ} {f : ℂ → ℂ},
    FewHits f a R q → (∀ z ∈ ball a R, f z ≠ 0) → 0 < D → r + 5*D ≤ R → r ≤ D*L →
    x ∈ closedBall a r → y ∈ closedBall a r → 1 ≤ B*‖f x‖ → 1 ≤ K*‖f y‖ := by
  obtain ⟨n,net⟩ := capacity 3 (safe_pos (margin_pos q))
  refine ⟨lift (grow B n (count 0 (2*L))) n,lift_one (grow_one u _ _) _,?_⟩
  intro a x y R D r f h z p s t b c e
  have k : dist x y ≤ D*span 0 (count 0 (2*L)) := by
    linarith only [mem_closedBall.mp b,mem_closedBall.mp c,t,dist_triangle_right x y a,
      mul_le_mul_of_nonneg_left (count_spec 0 (2*L)) p.le]
  have step' (j : ℕ) (z : ℂ) (w : z ∈ closedBall a r) (v : ℂ)
      (_ : v ∈ closedBall a r) (d : dist v z ≤ D*step (0+j))
      (m : ∃ t ∈ closedBall z D, 1 < grow B n j * ‖f t‖) :
      ∃ t ∈ closedBall v D, 1 < grow B n (j+1) * ‖f t‖ := by
    obtain ⟨t,e,q⟩ := m
    rw [grow]
    apply h.reach net p (grow_one u _ _) q
    · linarith only [d,dist_triangle_right v t z,mem_closedBall.mp e,
        mul_lt_mul_of_pos_left (step_small (0+j)) p,p]
    linarith only [dist_triangle t z a,mem_closedBall.mp e,mem_closedBall.mp w,s]
  obtain ⟨v,w,j⟩ := travel (P:= fun j z ↦ ∃ t ∈ closedBall z D, 1 < grow B n j * ‖f t‖)
    (convex_closedBall a r) b p ⟨x,mem_closedBall_self p.le,by rw [grow]; linarith only [e]⟩
    step' c k
  exact h.fill z net p (by linarith only [s,p,mem_closedBall.mp c]) w (grow_one u _ _) j

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
