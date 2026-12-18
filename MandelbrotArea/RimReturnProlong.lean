module

public import MandelbrotArea.RimReturnBand
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Following strictly decreasing derivatives to a larger radius
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Shape

variable {U V W H P Q : Set ℂ}

@[expose] public def Extends (c : ℂ) (R ε K : ℝ) :=
  ∀ {m U}, IsPreconnected U → ball 0 (2*R) ⊆ U → U ⊆ closedBall 0 (256*R) →
    critical m c ∈ U → R ≤ ‖critical m c‖ →
    ∃ k ≤ m, (quad c)^[k] 0 ∈ tube U (ε*R) ∧ K*‖dyn c k‖ < ‖dyn c (m+1)‖

@[expose] public def Crosses (c : ℂ) (n : ℕ) (R ε K : ℝ) :=
  ∃ I, Band c n R K I ∧ IsPreconnected (hull c R ε I) ∧
    ∃ i ∈ I, 128*R < ‖critical i c‖

public theorem prolong (h : Extends c R ε K) (t : 0 < R)
    (b : 0 < ε) (l : ε ≤ 1) (p : 1 ≤ K)
    (f : ∀ k ≤ n, size c k ≤ 4*R → ‖dyn c (n+1)‖ ≤ K*‖dyn c k‖)
    {m : ℕ} {I : Finset ℕ}
    (u : m ≤ n) (y : ‖dyn c (m+1)‖ ≤ ‖dyn c (n+1)‖)
    (g : Band c n R K I) (a : IsPreconnected (hull c R ε I))
    (z : hull c R ε I ⊆ closedBall 0 (256*R))
    (o : critical m c ∈ hull c R ε I) (e : R ≤ ‖critical m c‖)
    (v : ∀ i ∈ I, m ≤ i ∧ ‖dyn c (m+1)‖ ≤ ‖dyn c (i+1)‖) :
    Crosses c n R ε K := by
  have M : ball 0 (2*R) ⊆ hull c R ε I := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith only [t]))).trans subset_union_left
  obtain ⟨k,d,j,D⟩ := h a M z o e
  have q : 4*R < size c k := lt_of_not_ge fun x ↦
    (D.trans_le y).not_ge (f _ (d.trans u) x)
  cases k with
  | zero =>
    simp only [size,iterate_zero_apply,norm_zero] at q
    linarith only [q,t]
  | succ i =>
    rw [size,zero_start] at q
    rw [zero_start] at j
    obtain ⟨x,k,w⟩ := j
    have Y : ‖critical i c‖ ≤ 257*R := by
      have T := dist_triangle (critical i c) x 0
      rw [dist_zero_right,dist_zero_right] at T
      linarith only [T,w,mul_le_of_le_one_left t.le l,mem_closedBall_zero_iff.mp (z k)]
    have G := g.insert (j:=i) d u q Y D y v
    by_cases L : 128*R < ‖critical i c‖
    · refine ⟨_,G,?_,i,Finset.mem_insert_self _ _,L⟩
      rw [hull_insert]
      exact a.union' ⟨x,k,mem_closedBall.mpr (by rw [dist_comm];exact w.le)⟩
        (convex_closedBall _ _).isPreconnected
    obtain ⟨A,Z⟩ := extended a t l z (le_of_not_gt L) ⟨x,k,w⟩
    have E := (le_mul_of_one_le_left (norm_nonneg _) p).trans_lt D
    have H : critical i c ∈ hull c R ε (insert i I) := by
      rw [hull_insert]
      exact Or.inr (mem_closedBall_self (by positivity))
    refine prolong h t b l p f (m:=i) (by omega) (E.le.trans y) G A Z H
      (by linarith only [q,t]) ?_
    intro r X
    rcases Finset.mem_insert.mp X with X|X
    · rw [X]
      exact ⟨le_rfl,le_rfl⟩
    exact ⟨(Nat.le_of_lt d).trans (v _ X).1,E.le.trans (v _ X).2⟩
termination_by m
decreasing_by omega

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
