module

public import MandelbrotArea.ContactLower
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
# A minimum estimate across a disk with few preimages of one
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

public lemma FewHits.fill (h : FewHits f a R q) (w : ∀ z ∈ ball a R, f z ≠ 0)
    (s : Capacity 3 (safe (margin q)) n) (p : 0 < D)
    (l : dist x a + 4*D ≤ R) (m : y ∈ closedBall x D)
    (u : 1 ≤ B) (e : 1 < B*‖f y‖) : 1 ≤ lift B n * ‖f x‖ := by
  obtain ⟨I,b,t⟩ := h.hits
  obtain ⟨r,d,k,v⟩ := circles b x D p
  have j := p.trans d
  have g : closedBall x r ⊆ ball a R :=
    closedBall_subset_ball' (by linarith only [k,l,p])
  have m₁ := subset_closure (closedBall_subset_ball d m)
  have m₂ := subset_closure (mem_ball_self (x:=x) j)
  have f' (z) (u : z ∈ sphere x r) : Omits f z (margin q*D) := by
    have q' : ball z (margin q*D) ⊆ ball a R :=
      ball_subset_ball' (by
        linarith only [l,dist_triangle z x a,mem_sphere.mp u,k,p,
          mul_le_mul_of_nonneg_right (margin_le q) p.le])
    have h' (y) (i : y ∈ ball z (margin q*D)) (e : f y = 0 ∨ f y = 1) : False :=
      (mem_ball.mp i).not_ge ((v _ u _ (t _ (q' i) e)).trans_eq (dist_comm _ _))
    exact ⟨h.ana.mono q',fun _ i e ↦ h' _ i (.inl e),fun _ i e ↦ h' _ i (.inr e)⟩
  have o := one_pos.trans_le u
  have b : ∃ z ∈ sphere x r, 1 < B*‖f z‖ := by
    by_contra! h'
    rw [← div_lt_iff₀' o] at e
    apply e.not_ge
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (h.ana.mono (closure_ball_subset_closedBall.trans g)).differentiableOn.diffContOnCl ?_ m₁
    rw [frontier_ball _ j.ne']
    exact fun z u ↦ (le_div_iff₀' o).mpr (h' _ u)
  obtain ⟨z,hz,jz⟩ := b
  have nz (z) (m : z ∈ sphere x r) :=
    norm_pos_iff.mpr (w _ (g (sphere_subset_closedBall m)))
  have r' : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have h' : AnalyticOnNhd ℂ (fun y ↦ (f y)⁻¹) (ball a R) :=
    fun _ v ↦ (h.ana _ v).inv (w _ v)
  rw [← inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (w _ (g (mem_closedBall_self j.le)))),
    ← norm_inv]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h'.mono (closure_ball_subset_closedBall.trans g)).differentiableOn.diffContOnCl ?_ m₂
  rw [frontier_ball _ j.ne']
  intro z' hz'
  apply connected s (margin_pos q) p (isPreconnected_sphere r' x r)
    (a:=x) (fun _ k' ↦ by linarith only [mem_sphere.mp k',k,p])
    (fun _ m ↦ (f' _ m).inv) hz hz' u
  rw [norm_inv,inv_le_iff_one_le_mul₀ (nz _ hz)]
  exact jz.le

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
