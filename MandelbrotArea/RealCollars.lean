module

public import MandelbrotArea.DisjointTiles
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
# Pullback of a neighborhood free of whole competing intervals

Following the shortest interval argument of Sullivan, a neighborhood
may partly overlap other intervals. Only containment of an entire
competing interval is excluded. This suffices to continue the inverse
branch. See McMullen, Complex Dynamics and Renormalization, Lemma 11.3.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

public structure Collar (c : ℝ) (q i : ℕ) (A B : ℝ) : Prop where
  left : A < lo c q i
  right : hi c q i < B
  alone : ∀ j, 0 < j → j ≤ q → j ≠ i → (j < i ∨ 0 ∈ tile c q q) → ¬ tile c q j ⊆ Ioo A B

/-- The two possible branches and their endpoints. -/
@[expose] public def Lifts (c L R A B : ℝ) :=
  (0 ≤ L ∧ A = realMap c L ∧ B = realMap c R) ∨
    (R ≤ 0 ∧ A = realMap c R ∧ B = realMap c L)

variable {c z A B L R : ℝ} {q i : ℕ}

public lemma increasing (c : ℝ) {x y : ℝ} (p : 0 ≤ x) (h : x < y) :
    realMap c x < realMap c y := add_lt_add_left (pow_lt_pow_left₀ h p (by decide)) _

public lemma decreasing (c : ℝ) {x y : ℝ} (p : y ≤ 0) (h : x < y) :
    realMap c y < realMap c x := by
  simpa [realMap] using increasing c (neg_nonneg.mpr p) (neg_lt_neg h)

public lemma Lifts.maps (h : Lifts c L R A B) : MapsTo (realMap c) (Ioo L R) (Ioo A B) := by
  intro x hx
  rcases h with ⟨p,rfl,rfl⟩|⟨p,rfl,rfl⟩
  · exact ⟨increasing c p hx.1,increasing c (p.trans hx.1.le) hx.2⟩
  · exact ⟨decreasing c p hx.2,decreasing c (hx.2.le.trans p) hx.1⟩

public lemma Lifts.vertices (h : Lifts c L R A B) (l : L < lo c q i) (u : hi c q i < R) :
    (0 ≤ L ∧ A = realMap c L ∧ B = realMap c R ∧
      lo c q (i+1) = realMap c (lo c q i) ∧ hi c q (i+1) = realMap c (hi c q i)) ∨
    (R ≤ 0 ∧ A = realMap c R ∧ B = realMap c L ∧
      lo c q (i+1) = realMap c (hi c q i) ∧ hi c q (i+1) = realMap c (lo c q i)) := by
  have v : lo c q (i+1) = min (realMap c (lo c q i)) (realMap c (hi c q i)) ∧
      hi c q (i+1) = max (realMap c (lo c q i)) (realMap c (hi c q i)) := by
    rw [lo,show hi c q (i+1) = max (Q c (i+1)) (Q c (i+1+q)) from rfl,Nat.succ_add,Q_next,Q_next]
    rcases ends c q i with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f]; exact ⟨rfl,rfl⟩
    · rw [e,f,min_comm,max_comm]; exact ⟨rfl,rfl⟩
  rcases h with ⟨p,a,b⟩|⟨p,a,b⟩
  · have t : realMap c (lo c q i) ≤ realMap c (hi c q i) :=
      add_le_add_left (pow_le_pow_left₀ (p.trans l.le) (ordered _ _ _) _) _
    rw [min_eq_left t,max_eq_right t] at v
    exact Or.inl ⟨p,a,b,v⟩
  · have t : realMap c (hi c q i) ≤ realMap c (lo c q i) := by
      have k := pow_le_pow_left₀ (neg_nonneg.mpr (u.le.trans p))
        (neg_le_neg (ordered c q i)) 2
      rw [neg_sq,neg_sq] at k
      exact add_le_add_left k _
    rw [min_eq_right t,max_eq_left t] at v
    exact Or.inr ⟨p,a,b,v⟩

namespace Collar

public lemma contains (h : Collar c q i A B) : tile c q i ⊆ Ioo A B :=
  (Icc_subset_Ioo_iff (ordered c q i)).mpr ⟨h.left,h.right⟩

variable (r : Track c q) (p : 0 < i) (l : i < q) (h : Collar c q (i+1) A B)
include r p l h

public lemma clears : c ≤ A := by
  by_contra! e
  apply h.alone 1 (by decide) r.pos (by omega) (Or.inl (by omega))
  rw [tile,Icc_subset_Ioo_iff (ordered c q 1),start_lo]
  exact ⟨e,(r.right (by omega) l).trans ((ordered c q _).trans_lt h.right)⟩

omit r p in
private lemma valid (t : Lifts c L R A B) (a : L < lo c q i) (b : hi c q i < R) :
    Collar c q i L R := by
  refine ⟨a,b,fun j u v e w m ↦ ?_⟩
  rcases v.eq_or_lt with f|f
  · subst j
    have z := m (w.resolve_left (by omega))
    rcases t with k|k
    · exact k.1.not_gt z.1
    · exact k.1.not_gt z.2
  · apply h.alone (j+1) (by omega) f (by omega) (w.imp_left Nat.succ_lt_succ)
    exact (step_surj c q j).trans (image_subset_iff.mpr fun _ hx ↦ t.maps (m hx))

public lemma pull : ∃ L R, Collar c q i L R ∧ Lifts c L R A B := by
  have a := h.clears r p l
  let x := Real.sqrt (A-c)
  let y := Real.sqrt (B-c)
  have px : 0 ≤ x := Real.sqrt_nonneg _
  have py : 0 ≤ y := Real.sqrt_nonneg _
  have ex : A = realMap c x := by rw [realMap,show x^2=A-c from
    Real.sq_sqrt (by linarith),sub_add_cancel]
  have ey : B = realMap c y := by
    have k := h.contains (in_first c q (i+1))
    rw [realMap,show y^2=B-c from Real.sq_sqrt (by linarith [k.1,k.2]),sub_add_cancel]
  have t : MapsTo (realMap c) (tile c q i) (Ioo A B) := fun _ u ↦ h.contains (r.step p l u)
  have m := t (show lo c q i ∈ tile c q i from ⟨le_rfl,ordered _ _ _⟩)
  have n := t (show hi c q i ∈ tile c q i from ⟨ordered _ _ _,le_rfl⟩)
  rw [mem_Ioo,ex,ey] at m n
  simp only [realMap] at m n
  rcases r.side p l with d|d
  · have k : Lifts c x y A B := Or.inl ⟨px,ex,ey⟩
    exact ⟨x,y,valid l h k (by nlinarith [m.1]) (by nlinarith [n.2]),k⟩
  · have k : Lifts c (-y) (-x) A B := Or.inr ⟨neg_nonpos.mpr px,
      by simpa only [realMap,neg_sq] using ex,by simpa only [realMap,neg_sq] using ey⟩
    exact ⟨-y,-x,valid l h k (by nlinarith [m.2]) (by nlinarith [n.1]),k⟩

end Collar

end RealBounds

end
end MandelbrotArea.Periods.Renorm
