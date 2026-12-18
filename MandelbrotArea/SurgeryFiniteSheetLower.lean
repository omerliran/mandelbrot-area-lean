module

public import MandelbrotArea.SurgeryFiniteSheetUpper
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
# A lower bound at the center from a nonzero marked value away from the center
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


public theorem lower (q : ℕ) (L : ℝ) (u₀ : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a x : ℂ} {R D r : ℝ} {f : ℂ → ℂ},
    FewHits f a R q → Omits f a (2*D) → 0 < D → r + 5*D ≤ R → r ≤ D*L →
    x ∈ closedBall a r → 1 ≤ B*‖f x‖ → 1 ≤ K*‖f a‖ := by
  obtain ⟨n,net⟩ := capacity 3 (safe_pos (margin_pos q))
  refine ⟨Punctures.cost 2 (grow B n (Punctures.count 0 L)),Punctures.cost_one (grow_one u₀ _ _) _,?_⟩
  intro a x R D r f h u p s t y e
  have l := mem_closedBall.mp y
  have b : a ∈ closedBall a r := mem_closedBall_self (dist_nonneg.trans l)
  have k : dist x a ≤ D*span 0 (Punctures.count 0 L) :=
    (l.trans t).trans (mul_le_mul_of_nonneg_left (count_spec 0 L) p.le)
  have step' (j : ℕ) (z : ℂ) (w : z ∈ closedBall a r) (v : ℂ)
      (_ : v ∈ closedBall a r) (d : dist v z ≤ D*Punctures.step (0+j))
      (m : ∃ t ∈ closedBall z D, 1 < grow B n j * ‖f t‖) :
      ∃ t ∈ closedBall v D, 1 < grow B n (j+1) * ‖f t‖ := by
    obtain ⟨t,e,q⟩ := m
    rw [grow]
    apply h.reach net p (grow_one u₀ _ _) q
    · linarith only [d,dist_triangle_right v t z,mem_closedBall.mp e,
        mul_lt_mul_of_pos_left (Punctures.step_small (0+j)) p,p]
    linarith only [dist_triangle t z a,mem_closedBall.mp e,mem_closedBall.mp w,s]
  obtain ⟨v,w,y⟩ := Punctures.travel (P:= fun j z ↦ ∃ t ∈ closedBall z D, 1 < grow B n j * ‖f t‖)
    (convex_closedBall a r) y p ⟨x,mem_closedBall_self p.le,by rw [grow]; linarith only [e]⟩
    step' b k
  have j : Punctures.Core a (2*D) D D 2 := ⟨p,by linarith,by linarith⟩
  have m : 0 < ‖f v‖ := norm_pos_iff.mpr (u.nz _ (j.inside w))
  have z := j.apply w (mem_closedBall_self p.le) u.inv (grow_one u₀ n (Punctures.count 0 L))
    (by rw [norm_inv,inv_le_iff_one_le_mul₀ m]; exact y.le)
  rwa [norm_inv,inv_le_iff_one_le_mul₀
    (norm_pos_iff.mpr (u.nz _ (mem_ball_self (by positivity))))] at z

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
