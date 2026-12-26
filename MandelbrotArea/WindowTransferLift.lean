module

public import MandelbrotArea.WindowTransferLiftHolomorphic
import MandelbrotArea.AnalyticConnect
import MandelbrotArea.LiftConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of the center in a finite window

The endpoint functions lift the orbit labels on an analytic disk
joining the centers. On a smaller disk containing both points, a
finite shift puts the entire sequence under the rigidity bound.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

private lemma shift_bound {m : ℕ} {K : Set ℂ} {H : ℕ → ℕ → ℂ → ℂ}
    (k : IsCompact K) (c : ∀ i ≤ m, ContinuousOn (H 0 i) K)
    (last : ∀ j x, x ∈ K → H j m x = 0)
    (step : ∀ j i, i < m → ∀ x ∈ K, H (j+1) i x ^ 2 = H j (i+1) x - H j 0 x) :
    ∃ N : ℕ, ∀ j i, i ≤ m → ∀ x ∈ K, ‖H (N+j) i x‖ ≤ 8 := by
  choose B hB using fun i : Fin (m+1) ↦ k.exists_bound_of_continuousOn (c i.val (Nat.le_of_lt_succ i.isLt))
  obtain ⟨M,hM⟩ := Finite.bddAbove_range B
  have bound (j i : ℕ) (hi : i ≤ m) (x : ℂ) (hx : x ∈ K) :
      ‖H j i x‖ ≤ max 8 (M-j) := by
    induction j generalizing i with
    | zero =>
      let a : Fin (m+1) := ⟨i,Nat.lt_succ_of_le hi⟩
      rw [Nat.cast_zero,sub_zero]
      exact (hB a x hx).trans ((hM ⟨a,rfl⟩).trans (le_max_right _ _))
    | succ j ih =>
      rcases hi.lt_or_eq with b|rfl
      · have h : ‖H (j+1) i x‖^2 ≤ max 8 (M-j) + max 8 (M-j) := by
          rw [← norm_pow,step j i b x hx]
          exact (norm_sub_le _ _).trans (add_le_add (ih (i+1) b) (ih 0 (Nat.zero_le _)))
        rw [Nat.cast_succ]
        rcases le_total (M-j) 8 with t|t
        · rw [max_eq_left t] at h
          exact (show ‖H (j+1) i x‖ ≤ 8 by nlinarith).trans (le_max_left _ _)
        rw [max_eq_right t] at h
        refine le_trans ?_ (le_max_right _ _)
        nlinarith [sq_nonneg (M-j-8)]
      rw [last _ x hx,norm_zero]
      exact le_trans (by norm_num : (0:ℝ) ≤ 8) (le_max_left _ _)
  obtain ⟨N,p⟩ := exists_nat_gt M
  refine ⟨N,fun j i hi x hx ↦ (bound (N+j) i hi x hx).trans (max_le le_rfl ?_)⟩
  rw [Nat.cast_add]
  linarith [Nat.cast_nonneg (α:=ℝ) j]

/-- An open connected parameter window carrying the central path
classes contains at most one center with this period. -/
public theorem center_unique {m : ℕ} {D : Set ℂ} {a b : ℂ}
    (p : 0 < m) (o : IsOpen D) (c : IsPreconnected D)
    (v : ∀ x ∈ D, Marked m x) (t : Carry m D)
    (i : a ∈ D) (j : b ∈ D) (e : critical m a = 0) (f : critical m b = 0) : a = b := by
  obtain ⟨H,ana,last,step,fixed⟩ := t.holomorphic o v
  obtain ⟨r,w,q,_,hw,aq,sub,qa,qb⟩ := Visits.Sublevel.connector o c i j
  obtain ⟨R,u,l⟩ := exists_between (mem_ball_zero_iff.mp hw)
  have h := (norm_nonneg w).trans_lt u
  have d : closedBall (0:ℂ) R ⊆ ball 0 r := closedBall_subset_ball l
  have k := (isCompact_closedBall _ _).image_of_continuousOn (aq.continuousOn.mono d)
  have s := image_subset_iff.mpr (sub.mono d Subset.rfl)
  obtain ⟨N,bound⟩ := shift_bound (m:=m) (H:=H) k
    (fun i hi ↦ (ana 0 i hi).continuousOn.mono s)
    (fun j x hx ↦ last j x (s hx)) (fun j i hi x hx ↦ step j i hi x (s hx))
  let F (j i : ℕ) := H (N+j) i ∘ q
  have lifts : Rigidity.Lifts a m R F := by
    refine ⟨h,e,(v a i).1,?_,?_,?_,?_,?_⟩
    · intro n l hl
      simp only [F,comp_apply,qa]
      exact fixed a i e _ l hl
    · exact fun n x hx ↦ last _ _ (sub (d (ball_subset_closedBall hx)))
    · intro n l hl x hx
      have b := d (ball_subset_closedBall hx)
      exact (ana _ l hl _ (sub b)).comp (aq _ b)
    · exact fun n l hl x hx ↦ bound n l hl _ (mem_image_of_mem q (ball_subset_closedBall hx))
    intro n l hl x hx
    simp only [F,comp_apply,← Nat.add_assoc,step (N+n) l hl _ (sub (d (ball_subset_closedBall hx))),
      sub_add_cancel]
  refine lifts.rigid (mem_ball_zero_iff.mpr u) (fun n ↦ ?_)
  simp only [F,comp_apply,qb]
  exact fixed b j f _ 0 p.le

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
