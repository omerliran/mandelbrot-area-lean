module

public import MandelbrotArea.SurgeryCascadeTwo
public import MandelbrotArea.SparseTravel
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Analytic maps with finitely many hits of zero or one have controlled growth from a subdisk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FiniteSheet

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Contacts Rigidity


public lemma disk_bound (h : FewHits f c R q)
    (net : Capacity 3 (safe (Contacts.margin q)) n) (p : 0 < D)
    (l : dist x y ≤ 2*D) (k : dist x c + 4*D ≤ R)
    (v : 1 ≤ B) (m : ∀ z ∈ closedBall y D, ‖f z‖ ≤ B) :
    ‖f x‖ ≤ Contacts.lift B n := by
  by_cases e : y = x
  · subst y
    exact (m _ (mem_closedBall_self p.le)).trans (lift_mono v (Nat.zero_le _))
  obtain ⟨I,b,u⟩ := h.hits
  obtain ⟨r,d,t,w⟩ := circles b x (dist y x) p
  rw [dist_comm] at l
  have j := dist_nonneg.trans_lt d
  have o (z) (s : z ∈ sphere x r) : dist z x ≤ 3*D := by
    rw [mem_sphere.mp s]; linarith only [l,p,t]
  have f' (z) (s : z ∈ sphere x r) : Omits f z (Contacts.margin q*D) := by
    have q' : ball z (Contacts.margin q*D) ⊆ ball c R :=
      ball_subset_ball' (by
        linarith only [k,dist_triangle z x c,o _ s,mul_le_mul_of_nonneg_right (margin_le q) p.le])
    have a (y) (v : y ∈ ball z (Contacts.margin q*D)) (b : f y = 0 ∨ f y = 1) : False :=
      (mem_ball.mp v).not_ge ((w _ s _ (u _ (q' v) b)).trans_eq (dist_comm _ _))
    exact ⟨h.ana.mono q',fun _ v b ↦ a _ v (.inl b),fun _ v b ↦ a _ v (.inr b)⟩
  obtain ⟨z,r₁,r₂⟩ := touch e d
  have g : closedBall x r ⊆ ball c R := closedBall_subset_ball' (by linarith only [l,t,p,k])
  have r' : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.ana.mono (closure_ball_subset_closedBall.trans g)).differentiableOn.diffContOnCl ?_
    (subset_closure (mem_ball_self j))
  rw [frontier_ball _ j.ne']
  exact fun _ a ↦ Contacts.connected net (margin_pos q) p (isPreconnected_sphere r' x r) o f' r₁ a v
    (m z (mem_closedBall.mpr (by linarith only [r₂,t,p])))

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
