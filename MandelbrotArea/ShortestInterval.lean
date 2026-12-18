module

public import MandelbrotArea.RealCollars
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
# An explicit real bound via the shortest interval

A cross ratio bounded by three pulls back to one bounded by three.
The shortest interval has the requisite room. Pulling it back to
phase one gives a quantitative lower bound for the farther endpoint
in every noncentral phase.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

@[expose] public def Room (A a b B : ℝ) :=
  (B-A)*(b-a) ≤ 3*(a-A)*(B-b)

variable {c z x y A B L R : ℝ} {q i : ℕ}

public lemma Room.reverse (t : Room A x y B) : Room (-B) (-y) (-x) (-A) := by
  unfold Room at t ⊢
  linarith

public lemma Room.margin (h : Room A x y B) (l : A < x) (p : x < y) (u : y < B) :
    y-x ≤ 3*(B-y) := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr l)).mp
  unfold Room at h
  linarith [mul_le_mul_of_nonneg_left (show x-A ≤ B-A by linarith) (sub_nonneg.mpr p.le)]

public lemma Room.pull (h : Room (realMap c L) (realMap c x) (realMap c y) (realMap c R))
    (a : 0 ≤ L) (l : L < x) (p : x < y) (u : y < R) : Room L x y R := by
  have r : 0 < (x+L)*(R+y) := mul_pos (by linarith) (by linarith)
  have t : (x+L)*(R+y) ≤ (R+L)*(y+x) := by
    nlinarith [mul_nonneg (show 0 ≤ R-x by linarith) (show 0 ≤ y-L by linarith)]
  have f (s w : ℝ) : realMap c s-realMap c w = (s-w)*(s+w) := by unfold realMap; ring
  rw [Room,f,f,f,f] at h
  unfold Room
  apply (mul_le_mul_iff_left₀ r).mp
  have b := mul_le_mul_of_nonneg_left t
    (mul_nonneg (show 0 ≤ R-L by linarith) (show 0 ≤ y-x by linarith))
  linarith

public lemma Room.pull_flip
    (h : Room (realMap c R) (realMap c y) (realMap c x) (realMap c L))
    (a : R ≤ 0) (l : L < x) (p : x < y) (u : y < R) : Room L x y R := by
  have k : Room (realMap c (-R)) (realMap c (-y)) (realMap c (-x)) (realMap c (-L)) := by
    simpa only [realMap,neg_sq] using h
  have v := (k.pull (neg_nonneg.mpr a) (neg_lt_neg u) (neg_lt_neg p) (neg_lt_neg l)).reverse
  simpa only [neg_neg] using v

namespace Track
variable (r : Track c q)
include r

public lemma room_start (p : 0 < i) (u : i ≤ q) (b : Collar c q i A B)
    (t : Room A (lo c q i) (hi c q i) B) :
    ∃ L R, Collar c q 1 L R ∧ Room L (lo c q 1) (hi c q 1) R := by
  induction i,p using Nat.le_induction generalizing A B with
  | base => exact ⟨_,_,b,t⟩
  | succ i p ih =>
    obtain ⟨L,R,d,h⟩ := b.pull r p u
    apply ih (Nat.le_of_succ_le u) d
    rcases h.vertices d.left d.right with ⟨w,a,j,k,l⟩|⟨w,a,j,k,l⟩
    · rw [a,j,k,l] at t
      exact t.pull w d.left (r.strict p (Nat.le_of_succ_le u)) d.right
    · rw [a,j,k,l] at t
      exact t.pull_flip w d.left (r.strict p (Nat.le_of_succ_le u)) d.right

public lemma collar_start : ∃ L R, Collar c q 1 L R ∧ |Q c q|^2 ≤ 3*(R-hi c q 1) := by
  obtain ⟨s,p,l,m⟩ := r.shortest
  let w := width c q s
  have wp : 0 < w := r.size p l
  have b : Collar c q s (lo c q s-w) (hi c q s+w) := by
    refine ⟨by linarith,by linarith,fun j a v k _ h ↦ ?_⟩
    rw [tile,Icc_subset_Ioo_iff (ordered c q j)] at h
    have d : w ≤ hi c q j-lo c q j := m j a v
    rcases r.separate p l a v k.symm with e|e <;> linarith
  have t : Room (lo c q s-w) (lo c q s) (hi c q s) (hi c q s+w) := by
    unfold Room w width
    linarith
  obtain ⟨L,R,a,v⟩ := r.room_start p l b t
  refine ⟨L,R,a,?_⟩
  rw [← start_width]
  exact v.margin a.left (r.strict (by decide) r.pos) a.right

variable (mid : 0 ∈ tile c q q)
include mid

public theorem far_gap (p : 0 < i) (l : i < q) :
    4*|Q c q|^2 ≤ 3*far c q i^2 := by
  obtain ⟨L,R,b,h⟩ := r.collar_start
  rw [start_hi,sq_abs] at h
  by_contra! t
  rw [sq_abs] at t
  apply b.alone (i+1) (by omega) l (by omega) (Or.inr mid)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := step_surj c q i hx
  have a := sq_le_sq.mpr (show |z| ≤ |far c q i| from
    (inside_far hz).trans (le_abs_self _))
  have u := b.left
  rw [start_lo] at u
  change L < z^2+c ∧ z^2+c < R
  constructor <;> linarith [sq_nonneg z]

public theorem padded (p : 0 < i) (l : i < q) : 23/20 * |Q c q| ≤ far c q i := by
  have t := r.far_gap mid p l
  nlinarith [show 0 ≤ far c q i by unfold far; positivity,sq_nonneg |Q c q|]

end Track

public theorem Row.padded (r : Row c q) (p : 0 < i) (l : i < q) :
    23/20 * |Q c q| ≤ far c q i := r.track.padded r.crosses p l

end RealBounds

end
end MandelbrotArea.Periods.Renorm
