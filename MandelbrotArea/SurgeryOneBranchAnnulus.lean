module

public import MandelbrotArea.SurgeryFiniteSheetCrowd
public import MandelbrotArea.RescaleRootComparison
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Propagating smallness from the inner boundary of an annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public theorem annulus (p : 0 < r) (t : r < d) (u : d < R) (l : dist a c = d)
    (h : AnalyticOnNhd ℂ f (closedBall c R)) (n : ℕ)
    (i : ∀ z ∈ sphere c r, ‖f z‖ ≤ B*r^n) (o : ∀ z ∈ sphere c R, ‖f z‖ ≤ B*R^n) :
    ‖f a‖ ≤ B*d^n := by
  let S := ball c R \ closedBall c r
  let g := fun z ↦ f z / (z-c)^n
  have w : IsOpen S := isOpen_ball.sdiff isClosed_closedBall
  have y : a ∈ S := ⟨mem_ball.mpr (l.trans_lt u),fun j ↦ t.not_ge
    (l.ge.trans (mem_closedBall.mp j))⟩
  have s : closure S ⊆ closedBall c R := closure_minimal
    (fun _ j ↦ ball_subset_closedBall j.1) isClosed_closedBall
  have k : closure S ⊆ (ball c r)ᶜ := closure_minimal
    (fun _ j l ↦ j.2 (ball_subset_closedBall l)) isOpen_ball.isClosed_compl
  have m (z) (j : z ∈ closure S) : 0 < dist z c :=
    p.trans_le (le_of_not_gt fun t ↦ k j (mem_ball.mpr t))
  have q : AnalyticOnNhd ℂ g (closure S) := by
    intro z j
    exact (h _ (s j)).div ((analyticAt_id.sub analyticAt_const).pow _)
      (pow_ne_zero _ (sub_ne_zero.mpr (dist_pos.mp (m z j))))
  have x : ‖g a‖ ≤ B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball.subset (show S ⊆ ball c R from fun _ t ↦ t.1))
      q.differentiableOn.diffContOnCl ?_ (subset_closure y)
    intro z v
    rw [frontier,w.interior_eq] at v
    rw [show g z = f z / (z-c)^n from rfl,norm_div,norm_pow,← dist_eq_norm,
      div_le_iff₀ (pow_pos (m _ v.1) n)]
    rcases (mem_closedBall.mp (s v.1)).eq_or_lt with e|e
    · rw [e]; exact o _ (mem_sphere.mpr e)
    have b : dist z c = r := le_antisymm
      (le_of_not_gt fun h ↦ v.2 ⟨mem_ball.mpr e,fun t ↦ h.not_ge (mem_closedBall.mp t)⟩)
      (le_of_not_gt fun t ↦ k v.1 (mem_ball.mpr t))
    rw [b]; exact i _ (mem_sphere.mpr b)
  unfold g at x
  rwa [norm_div,norm_pow,← dist_eq_norm,l,div_le_iff₀ (pow_pos (p.trans t) n)] at x

end OneBranch

end
end MandelbrotArea.Periods.Surgery
