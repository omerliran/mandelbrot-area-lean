module

public import MandelbrotArea.RealTiles
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Disjointness, positive lengths and shortest intervals

Two colliding intervals would collide again when one reaches the central
interval. The strict visit inequalities rule that out.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

namespace Track

variable {c x : ℝ} {q i j : ℕ} (r : Track c q)
include r

public lemma iterates (p : 0 < i) (k : ℕ) (l : i+k ≤ q) :
    MapsTo (realMap c)^[k] (tile c q i) (tile c q (i+k)) := by
  induction k with
  | zero => exact mapsTo_id _
  | succ k ih =>
    rw [iterate_succ']
    exact (r.step (show 0 < i+k by omega) l).comp (ih (by omega))

public lemma central_disjoint (p : 0 < i) (l : i < q) :
    Disjoint (tile c q i) (tile c q q) := by
  rw [disjoint_left]
  intro x hx h
  have t := inside_far h
  rw [r.close,abs_le] at t
  obtain ⟨a,b⟩ := mem_Icc.mp hx
  rcases r.sides p l with u|u <;> linarith

public lemma prior (p : 0 < i) (k : i < j) (l : j ≤ q) :
    Disjoint (tile c q i) (tile c q j) := by
  rw [disjoint_left]
  intro x hx hy
  have a := r.iterates p (q-j) (by omega) hx
  have b := r.iterates (show 0 < j by omega) (q-j) (by omega) hy
  rw [Nat.add_sub_of_le l] at b
  exact disjoint_left.mp (r.central_disjoint (by omega) (by omega : i+(q-j) < q)) a b

public lemma separate (p : 0 < i) (l : i ≤ q) (u : 0 < j) (v : j ≤ q) (e : i ≠ j) :
    hi c q i < lo c q j ∨ hi c q j < lo c q i := by
  have d : Disjoint (tile c q i) (tile c q j) := by
    rcases lt_or_gt_of_ne e with a|a
    · exact r.prior p a v
    · exact (r.prior u a l).symm
  by_contra! h
  exact (disjoint_left.mp d) (a := max (lo c q i) (lo c q j))
    ⟨le_max_left _ _,max_le (ordered _ _ _) h.1⟩
    ⟨le_max_right _ _,max_le h.2 (ordered _ _ _)⟩

public lemma right (p : 1 < i) (l : i ≤ q) : hi c q 1 < lo c q i := by
  have h : c ≤ lo c q i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [lo,Nat.succ_add,Q_next,Q_next]
    exact le_min (by linarith [sq_nonneg (Q c j)]) (by linarith [sq_nonneg (Q c (j+q))])
  exact (r.separate (by decide) r.pos (by omega) l p.ne).resolve_right (by
    rw [start_lo]; linarith [ordered c q i])

public lemma size (p : 0 < i) (l : i ≤ q) : 0 < width c q i := by
  induction i,p using Nat.le_induction with
  | base => rw [start_width,sq_abs]; exact sq_pos_of_ne_zero r.nonzero
  | succ i p ih =>
    have k := ih (Nat.le_of_succ_le l)
    rw [width_eq,abs_pos,sub_ne_zero] at k ⊢
    rw [Nat.succ_add,Q_next,Q_next,ne_eq,add_right_cancel_iff,sq_eq_sq_iff_eq_or_eq_neg]
    intro v
    have e := v.resolve_left k
    have a := in_first c q i
    have b := in_last c q i
    rcases r.side p l with h|h
    · linarith [a.1,b.1]
    · linarith [a.2,b.2]

public lemma strict (p : 0 < i) (l : i ≤ q) : lo c q i < hi c q i :=
  sub_pos.mp (r.size p l)

public lemma shortest : ∃ s, 0 < s ∧ s ≤ q ∧
    ∀ j, 0 < j → j ≤ q → width c q s ≤ width c q j := by
  obtain ⟨s,h,m⟩ := Finset.exists_min_image (Finset.Icc 1 q) (width c q)
    ⟨q,Finset.mem_Icc.mpr ⟨r.pos,le_rfl⟩⟩
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp h
  exact ⟨s,a,b,fun j u v ↦ m j (Finset.mem_Icc.mpr ⟨u,v⟩)⟩

end Track

end RealBounds

end
end MandelbrotArea.Periods.Renorm
