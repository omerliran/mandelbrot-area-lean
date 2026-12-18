module

public import MandelbrotArea.OrbitBridge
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
Lifting a two-variable family preserves its endpoints.
The two traces match by uniqueness of the chosen square roots.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a b z w : ℂ} {n i j : ℕ} {r : ℝ} {H G : ℕ → ℂ × ℂ → ℂ}

namespace Bridge
variable (h : Bridge a b z n r H) (u : Successor n r H G)
include h u

public lemma nonzero (p : i < n) (t) (ht : t ∈ bidisk r) : G i t ≠ 0 := by
  intro e
  have w := u.sq i p t ht
  rw [e,zero_pow (by decide : (2:ℕ) ≠ 0)] at w
  exact h.apart 0 (i+1) (Nat.succ_pos _) p t ht (sub_eq_zero.mp w.symm).symm

public lemma next_bound (p : i ≤ n) (t) (ht : t ∈ bidisk r) : ‖G i t‖ ≤ 8 := by
  rcases p.lt_or_eq with l|rfl
  · have v : ‖G i t‖^2 ≤ 8+8 := by
      rw [← norm_pow,u.sq _ l _ ht]
      exact (norm_sub_le _ _).trans
        (add_le_add (h.bound _ l _ ht) (h.bound 0 (Nat.zero_le _) _ ht))
    nlinarith
  · rw [u.zero _ ht,norm_zero]; norm_num

public lemma next_apart (p : i < j) (e : j ≤ n) (t) (ht : t ∈ bidisk r) :
    G i t ≠ G j t := by
  rcases e.lt_or_eq with l|rfl
  · intro v
    have b := congrArg (fun x : ℂ ↦ x^2) v
    simp only [u.sq i (p.trans l) t ht,u.sq j l t ht] at b
    exact h.apart _ _ (Nat.succ_lt_succ p) l t ht (sub_left_inj.mp b)
  · rw [u.zero t ht]; exact h.nonzero u p t ht

public lemma traces (p : i ≤ n) (t) (ht : t ∈ ball (0:ℂ) r) :
    G i (t,1) = H i (t,0) := by
  rcases p.lt_or_eq with v|rfl
  · apply root_unique isOpen_ball (convex_ball (0:ℂ) r).isPreconnected
      (mem_ball_self h.pos) (slice (u.ana i v.le) one_mem_two) (slice (h.ana i v.le) zero_mem_two)
      (h.nonzero u v (0,1) ⟨mem_ball_self h.pos,one_mem_two⟩) (u.match_first _ v) _ ht
    exact fun x hx ↦ (u.sq _ v (x,1) ⟨hx,one_mem_two⟩).trans (h.lifts i v x hx).symm
  · exact (u.zero (t,1) ⟨ht,one_mem_two⟩).trans (h.zero (t,0) ⟨ht,zero_mem_two⟩).symm

public lemma fixed {x c : ℂ} (hx : x ∈ ball (0:ℂ) r)
    (k : ∀ i ≤ n, ∀ w ∈ ball (0:ℂ) 2, H i (x,w) = critical i c)
    (i) (p : i ≤ n) (w) (hw : w ∈ ball (0:ℂ) 2) : G i (x,w) = critical i c := by
  have t := (h.traces u p x hx).trans (k i p 0 zero_mem_two)
  rcases p.lt_or_eq with v|rfl
  · apply root_unique isOpen_ball (convex_ball (0:ℂ) 2).isPreconnected one_mem_two
      (column (u.ana i v.le) hx) (g := fun _ ↦ critical i c) analyticOnNhd_const
      (h.nonzero u v (x,1) ⟨hx,one_mem_two⟩) t _ hw
    intro y hy
    rw [u.sq _ v (x,y) ⟨hx,hy⟩,k _ v _ hy,k _ (Nat.zero_le _) _ hy,critical,critical,
      id_eq,add_sub_cancel_right]
  · rw [← t,u.zero _ ⟨hx,hw⟩,u.zero _ ⟨hx,one_mem_two⟩]

public theorem lift : Bridge a b z n r G := by
  refine ⟨h.pos,h.inside,u.ana,fun _ ↦ h.next_bound u,fun _ _ ↦ h.next_apart u,u.zero,
    h.fixed u (mem_ball_self h.pos) h.start,h.fixed u h.inside h.finish,?_⟩
  intro i p t ht
  rw [u.sq i p (t,0) ⟨ht,zero_mem_two⟩,h.traces u p t ht,
    h.traces u (Nat.zero_le _) t ht]

end Bridge

end
end MandelbrotArea.Rigidity
