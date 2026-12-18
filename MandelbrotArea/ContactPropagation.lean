module

public import MandelbrotArea.ContactOscillation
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Moving a lower bound through a disk with a bounded number of exceptional points.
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

public lemma boundary (p : 0 < r) (h : AnalyticOnNhd ℂ f (closedBall y r))
    (v : 1 ≤ B) (b : 1 < B*‖f y‖) :
    ∃ z ∈ sphere y r, 1 < B*‖f z‖ := by
  have k := one_pos.trans_le v
  by_contra! t
  rw [← div_lt_iff₀' k] at b
  apply b.not_ge
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl ?_
    (subset_closure (mem_ball_self p))
  intro z w
  rw [frontier_ball _ p.ne'] at w
  exact (le_div_iff₀' k).mpr (t z w)

public structure FewHits (f : ℂ → ℂ) (a : ℂ) (R : ℝ) (q : ℕ) : Prop where
  ana : AnalyticOnNhd ℂ f (ball a R)
  hits : ∃ I : Finset ℂ, I.card ≤ q ∧
    ∀ z ∈ ball a R, (f z = 0 ∨ f z = 1) → z ∈ I

namespace FewHits
variable (h : FewHits f a R q) (net : Capacity 3 (safe (margin q)) n) (pos : 0 < D)
include h net pos

public lemma reach (v : 1 ≤ B) (b : 1 < B*‖f y‖)
    (l : dist x y ≤ 2*D) (k : dist y a + 4*D ≤ R) :
    ∃ z ∈ closedBall x D, 1 < 2*lift B n * ‖f z‖ := by
  have p := pos
  by_cases e : x = y
  · subst x
    refine ⟨y,mem_closedBall_self p.le,?_⟩
    apply b.trans_le
    exact mul_le_mul_of_nonneg_right
      (by linarith only [show B ≤ lift B n from lift_mono v (Nat.zero_le n),v]) (norm_nonneg _)
  obtain ⟨I,m,u⟩ := h.hits
  obtain ⟨r,d,t,w⟩ := circles m y (dist x y) p
  have j := dist_nonneg.trans_lt d
  have o (z) (s : z ∈ sphere y r) : dist z y ≤ 3*D := by
    rw [mem_sphere.mp s]; linarith
  have f' (z) (s : z ∈ sphere y r) : Omits f z (margin q*D) := by
    have q' : ball z (margin q*D) ⊆ ball a R :=
      ball_subset_ball' (by
        linarith only [k,dist_triangle z y a,o _ s,mul_le_mul_of_nonneg_right (margin_le q) p.le])
    have l (x) (v : x ∈ ball z (margin q*D)) (b : f x = 0 ∨ f x = 1) : False :=
      (mem_ball.mp v).not_ge ((w _ s _ (u _ (q' v) b)).trans_eq (dist_comm _ _))
    exact ⟨h.ana.mono q',fun _ v b ↦ l _ v (.inl b),fun _ v b ↦ l _ v (.inr b)⟩
  obtain ⟨z,r₁,r₂⟩ := touch e d
  have g : closedBall y r ⊆ ball a R := by
    intro t' u
    exact mem_ball.mpr (by linarith only [dist_triangle t' y a,k,p,l,t,mem_closedBall.mp u])
  obtain ⟨c,c₁,c₂⟩ := boundary j (h.ana.mono g) v b
  have r' : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have nz (u) (s : u ∈ sphere y r) : 0 < ‖f u‖ :=
    norm_pos_iff.mpr ((f' u s).nz _ (mem_ball_self (mul_pos (margin_pos q) p)))
  have a := connected net (margin_pos q) p (isPreconnected_sphere r' y r) o
    (fun _ l ↦ (f' _ l).inv) c₁ r₁ v
    (by rw [norm_inv,inv_le_iff_one_le_mul₀ (nz _ c₁)]; exact c₂.le)
  rw [norm_inv,inv_le_iff_one_le_mul₀ (nz _ r₁)] at a
  exact ⟨z,mem_closedBall.mpr (by linarith only [p,t,r₂]),by linarith only [a]⟩

end FewHits

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
