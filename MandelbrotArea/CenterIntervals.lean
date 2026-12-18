module

public import MandelbrotArea.DyadicHistory
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Successive center intervals

At the left zero the next signed return initially decreases.
Its last crossing before the chosen parameter is a new zero with
positive signed values on the right. On the resulting interval
the quotient of successive returns is increasing.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

public structure Branch (j : ℕ) (a t : ℝ) : Prop where
  lt : a < t
  root : p j a = 0
  history : ∀ x ∈ Icc a t, History j x
  pos : ∀ x ∈ Ioc a t, 0 < p j x

variable {j : ℕ} {a b t : ℝ}

public lemma ratio_increases (d : ∀ x ∈ Icc a b, History j x)
    (v : ∀ x ∈ Icc a b, 0 < p j x) (q : ∀ x ∈ Icc a b, 0 ≤ p (j+1) x) :
    StrictMonoOn (ratio j) (Icc a b) := by
  have g (x : ℝ) (hx : x ∈ Icc a b) := (d x hx).ratio_deriv (v x hx) (q x hx)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx ↦ (g x hx).choose_spec.1.continuousAt.continuousWithinAt)
  intro x hx
  obtain ⟨_,l,m⟩ := g _ (interior_subset hx)
  rwa [l.deriv]

namespace Branch

variable (d : Branch j a t)
include d

public lemma negative : H (j+1) a < 0 := by
  have v := (d.history _ (left_mem_Icc.mpr d.lt.le)).speed
  rw [H_next,d.root,zero_pow (by decide : 2 ≠ 0)]
  change 0 < h j a 0 at v
  linarith

public lemma last (g : 0 < p (j+1) t) :
    ∃ b ∈ Ioo a t, p (j+1) b = 0 ∧ ∀ x ∈ Ioc b t, 0 < p (j+1) x := by
  have z : p (j+1) a = 0 := by
    rw [p_next,d.root,zero_pow (by decide : 2 ≠ 0)]
    exact neg_eq_zero.mpr d.root
  exact final_crossing (p_continuous _) d.lt z (p_deriv _ _) d.negative g

public theorem child (g : 0 < p (j+1) t) (f : p (j+1) t ≤ 42/100 * p j t) :
    ∃ b ∈ Ioo a t, Branch (j+1) b t := by
  obtain ⟨b,hb,l,q⟩ := d.last g
  have a1 (x : ℝ) (hx : x ∈ Icc b t) : History j x :=
    d.history x ⟨hb.1.le.trans hx.1,hx.2⟩
  have a2 (x : ℝ) (hx : x ∈ Icc b t) : 0 < p j x :=
    d.pos x ⟨hb.1.trans_le hx.1,hx.2⟩
  have a3 (x : ℝ) (hx : x ∈ Icc b t) : 0 ≤ p (j+1) x := by
    rcases hx.1.eq_or_lt with rfl|m
    · exact l.ge
    · exact (q x ⟨m,hx.2⟩).le
  have u := ratio_increases a1 a2 a3
  refine ⟨b,hb,hb.2,l,?_,q⟩
  intro x hx
  have k := right_mem_Icc.mpr hb.2.le
  exact (a1 x hx).succ (a2 x hx) ⟨a3 x hx,(div_le_iff₀ (a2 x hx)).mp
    ((u.monotoneOn hx k hx.2).trans ((div_le_iff₀ (a2 _ k)).mpr f))⟩

public theorem H_pos : 0 < H j a :=
  (d.history a (left_mem_Icc.mpr d.lt.le)).speed

public theorem m_bound (r : Ratio j t) : p j t*m j a 0 ≤ 183/100 := by
  have z := right_mem_Icc.mpr d.lt.le
  have b := d.pos t ⟨d.lt,le_rfl⟩
  have s : MonotoneOn (fun x ↦ m j x 0) (Icc a t) :=
    rise fun x hx ↦ ⟨_,m_param j x 0,(d.history _ hx).mixed⟩
  exact (mul_le_mul_of_nonneg_left (s (left_mem_Icc.mpr d.lt.le) z d.lt.le) b.le).trans
    (((d.history _ z).control b).m0 r).2

end Branch

public theorem History.branch (v : History j t) (h : 0 < p j t) : ∃ a, Branch j a t := by
  induction j with
  | zero =>
    have w : 0 < t := by simpa [p,G] using h
    exact ⟨0,w,by simp [p,G],fun x _ i hi ↦ False.elim (Nat.not_lt_zero i hi),
      fun _ hx ↦ by simpa [p,G] using hx.1⟩
  | succ j ih =>
    obtain ⟨a,d⟩ := ih (v.mono (Nat.le_succ _)) v.previous.1.pos
    obtain ⟨b,_,f⟩ := d.child h v.previous.2.bound
    exact ⟨b,f⟩

end
end MandelbrotArea.Periods.Doubling
