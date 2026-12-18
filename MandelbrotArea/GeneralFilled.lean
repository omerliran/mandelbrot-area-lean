module

public import MandelbrotArea.AttractDecay
public import MandelbrotArea.SquaredDepth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Compactness and connectedness for an arbitrary restriction

The compact pullbacks of the closed source are nested. When zero
does not escape, each pullback is connected by the critical-fiber
argument. No separation between the translated sets is required.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace QuadraticLike

variable {f : ℂ → ℂ} {U V : Set ℂ}

private def pull (f : ℂ → ℂ) (U : Set ℂ) : ℕ → Set ℂ
  | 0 => closure U
  | n+1 => U ∩ f ⁻¹' pull f U n

private lemma nested (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) :
    pull f U (n+1) ⊆ pull f U n := by
  induction n with
  | zero => exact inter_subset_left.trans subset_closure
  | succ n ih => exact inter_subset_inter_right _ (preimage_mono ih)

private lemma subset (n : ℕ) : pull f U n ⊆ closure U := by
  cases n with
  | zero => exact Subset.rfl
  | succ _ => exact inter_subset_left.trans subset_closure

private lemma in_pull {x : ℂ} (h : x ∈ filled f U) (n : ℕ) : x ∈ pull f U n := by
  induction n generalizing x with
  | zero => exact subset_closure (show x ∈ U from h 0)
  | succ n ih =>
    refine ⟨h 0,ih (x := f x) (fun i ↦ ?_)⟩
    rw [← iterate_succ_apply]
    exact h _

private lemma limit : filled f U = ⋂ n : ℕ, pull f U n := by
  ext x
  rw [mem_iInter]
  refine ⟨in_pull,?_⟩
  intro hx i
  induction i generalizing x with
  | zero => exact (show x ∈ U ∩ f ⁻¹' pull f U 0 from hx 1).1
  | succ i ih =>
    rw [iterate_succ_apply]
    exact ih (f x) (fun n ↦ (show x ∈ U ∩ f ⁻¹' pull f U n from hx (n+1)).2)

variable (h : QuadraticLike f U V)
include h

private lemma compact_pull (n : ℕ) : IsCompact (pull f U n) := by
  induction n with
  | zero => exact h.relatively_compact
  | succ i ih => exact h.proper _ ((subset i).trans h.inside) ih

public theorem compact : IsCompact (filled f U) := by
  rw [limit]
  exact (h.compact_pull 0).of_isClosed_subset
    (isClosed_iInter fun i ↦ (h.compact_pull i).isClosed) (iInter_subset _ _)

public theorem connected (a : Continuous f) (b : IsOpenMap f)
    (z : 0 ∈ filled f U) : IsConnected (filled f U) := by
  have cp (i : ℕ) : IsPreconnected (pull f U i) := by
    induction i with
    | zero =>
      obtain ⟨φ,_,j,_,_⟩ := h.degree_two
      have d : IsPreconnected disk := (convex_ball _ _).isPreconnected
      have u : IsPreconnected U := j.bij.image_eq ▸ (d.image _ j.analytic.continuousOn)
      exact u.closure
    | succ i ih =>
      have w : f 0 ∈ filled f U := by
        intro j
        rw [← iterate_succ_apply]
        exact z _
      exact preconnected_preimage a b h.open_source (h.compact_pull (i+1)) ih
        (in_pull w i) (fun _ x _ y m n ↦
          (h.critical_fiber x m).trans (h.critical_fiber y n).symm)
  refine ⟨⟨0,z⟩,?_⟩
  rw [limit]
  exact nested_preconnected (nested f U) h.compact_pull cp

end QuadraticLike

end
end MandelbrotArea.Periods.Renorm
