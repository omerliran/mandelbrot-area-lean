module

public import MandelbrotArea.JointRoot
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Join a motion of the marked critical orbit to its first lift.
At each end of the path in the first variable the motion is fixed
as the second variable travels from one to zero.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

@[expose] public def bidisk (r : ℝ) :=
  ball (0:ℂ) r ×ˢ ball (0:ℂ) 2

public structure Bridge (a b z : ℂ) (n : ℕ) (r : ℝ) (H : ℕ → ℂ × ℂ → ℂ) : Prop where
  pos : 0 < r
  inside : z ∈ ball (0:ℂ) r
  ana : ∀ i ≤ n, AnalyticOnNhd ℂ (H i) (bidisk r)
  bound : ∀ i ≤ n, ∀ t ∈ bidisk r, ‖H i t‖ ≤ 8
  apart : ∀ i j, i < j → j ≤ n → ∀ t ∈ bidisk r, H i t ≠ H j t
  zero : ∀ t ∈ bidisk r, H n t = 0
  start : ∀ i ≤ n, ∀ w ∈ ball (0:ℂ) 2, H i (0,w) = critical i a
  finish : ∀ i ≤ n, ∀ w ∈ ball (0:ℂ) 2, H i (z,w) = critical i b
  lifts : ∀ i < n, ∀ t ∈ ball (0:ℂ) r, H i (t,0)^2 = H (i+1) (t,1)-H 0 (t,1)

public structure Successor (n : ℕ) (r : ℝ) (H G : ℕ → ℂ × ℂ → ℂ) : Prop where
  ana : ∀ i ≤ n, AnalyticOnNhd ℂ (G i) (bidisk r)
  zero : ∀ t ∈ bidisk r, G n t = 0
  sq : ∀ i < n, ∀ t ∈ bidisk r, G i t ^ 2 = H (i+1) t - H 0 t
  match_first : ∀ i < n, G i (0,1) = H i (0,0)

variable {a b z w : ℂ} {n i j : ℕ} {r : ℝ} {H G : ℕ → ℂ × ℂ → ℂ}

public lemma slice {f : ℂ × ℂ → ℂ} (h : AnalyticOnNhd ℂ f (bidisk r)) (p : w ∈ ball (0:ℂ) 2) :
    AnalyticOnNhd ℂ (fun t ↦ f (t,w)) (ball (0:ℂ) r) :=
  fun t ht ↦ (h (t,w) ⟨ht,p⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

public lemma column {f : ℂ × ℂ → ℂ} (h : AnalyticOnNhd ℂ f (bidisk r)) (p : z ∈ ball (0:ℂ) r) :
    AnalyticOnNhd ℂ (fun t ↦ f (z,t)) (ball (0:ℂ) 2) :=
  fun t ht ↦ (h (z,t) ⟨p,ht⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

public lemma zero_mem_two : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self two_pos
public lemma one_mem_two : (1:ℂ) ∈ ball (0:ℂ) 2 := by norm_num

namespace Bridge
variable (h : Bridge a b z n r H)
include h

public lemma closed : critical n a = 0 :=
  (h.start n le_rfl 0 zero_mem_two).symm.trans (h.zero (0,0) ⟨mem_ball_self h.pos,zero_mem_two⟩)

public lemma first (i) (p : i < n) : critical i a ≠ 0 := by
  intro e
  apply h.apart i n p le_rfl (0,0) ⟨mem_ball_self h.pos,zero_mem_two⟩
  exact (h.start i p.le 0 zero_mem_two).trans
    (e.trans (h.zero (0,0) ⟨mem_ball_self h.pos,zero_mem_two⟩).symm)

public lemma successor : ∃ G, Successor n r H G := by
  have f (i : ℕ) : ∃ g, AnalyticOnNhd ℂ g (bidisk r) ∧
      (i = n → ∀ t ∈ bidisk r, g t = 0) ∧
      (i < n → (∀ t ∈ bidisk r, g t ^ 2 = H (i+1) t - H 0 t) ∧ g (0,1) = H i (0,0)) := by
    by_cases p : i < n
    · obtain ⟨g,d,u,b⟩ := joint_root (isOpen_ball.prod isOpen_ball)
        ((convex_ball _ _).prod (convex_ball _ _)) (a := ((0,1) : ℂ × ℂ)) ⟨mem_ball_self h.pos,one_mem_two⟩
        ((h.ana (i+1) p).fun_sub (h.ana 0 (Nat.zero_le _)))
        (fun t ht ↦ sub_ne_zero.mpr (h.apart 0 (i+1) (Nat.succ_pos _) p t ht).symm)
        (h.lifts i p 0 (mem_ball_self h.pos))
      exact ⟨g,d,fun e ↦ (p.ne e).elim,fun _ ↦ ⟨b,u⟩⟩
    · exact ⟨fun _ ↦ 0,analyticOnNhd_const,fun _ _ _ ↦ rfl,fun t ↦ (p t).elim⟩
  choose G k u v using f
  exact ⟨G,fun i _ ↦ k i,u n rfl,fun i hi ↦ (v i hi).1,fun i hi ↦ (v i hi).2⟩

end Bridge

end
end MandelbrotArea.Rigidity
