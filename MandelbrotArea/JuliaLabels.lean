module

public import MandelbrotArea.JuliaExpansion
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Labels near a puncture

On a punctured neighborhood in the filled set, two points are
related when a compact connected piece joins them there. A
continuous map into another such neighborhood preserves this
relation. This works even when several arms meet at the puncture.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}

@[expose] public def Link (c : ℂ) (U : Set ℂ) (x y : ℂ) :=
  ∃ K, Piece c K ∧ K ⊆ U ∧ x ∈ K ∧ y ∈ K

public lemma link_self (h : x ∈ body c) (v : x ∈ U) : Link c U x x :=
  ⟨_,Piece.single h,singleton_subset_iff.mpr v,rfl,rfl⟩

public lemma Link.symm (u : Link c U x y) : Link c U y x := by
  obtain ⟨S,k,v,t,r⟩ := u
  exact ⟨S,k,v,r,t⟩

public lemma Link.trans (u : Link c U x y) (v : Link c U y z) : Link c U x z := by
  obtain ⟨K,k,l,i,j⟩ := u
  obtain ⟨S,s,t,b,a⟩ := v
  exact ⟨_,k.union s ⟨y,j,b⟩,union_subset l t,Or.inl i,Or.inr a⟩

public lemma Link.mem (u : Link c U x y) : y ∈ body c ∧ y ∈ U := by
  obtain ⟨K,k,l,_,a⟩ := u
  exact ⟨k.sub a,l a⟩

public lemma Link.map (u : Link c U x y) (v : ∀ w ∈ U, ContinuousAt G w)
    (p : ∀ w ∈ U, w ∈ body c → G w ∈ body c ∧ G w ∈ V) : Link c V (G x) (G y) := by
  obtain ⟨K,k,l,a,b⟩ := u
  have d : ContinuousOn G K := fun w m ↦ (v w (l m)).continuousWithinAt
  exact ⟨_,⟨k.compact.image_of_continuousOn d,k.conn.image G d,
    image_subset_iff.mpr fun w m ↦ (p w (l m) (k.sub m)).1⟩,
    image_subset_iff.mpr fun w m ↦ (p w (l m) (k.sub m)).2,
    mem_image_of_mem _ a,mem_image_of_mem _ b⟩

public lemma Link.label (u : Link c {z}ᶜ x y)
    (h : Recurrence.Nonrecurrent c) :
    z ∈ arc c 0 x ↔ z ∈ arc c 0 y := by
  obtain ⟨K,k,l,a,b⟩ := u
  exact reciprocal_cut h (origin h.mem) (k.sub a) (k.sub b)
    fun m ↦ l (k.span a b m) rfl

public lemma link_near (h : Recurrence.Nonrecurrent c)
    (a : x ∈ body c) (b : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, y ∈ body c → Link c U x y := by
  obtain ⟨K,k,t,r,p,d⟩ := h.shrinking.neighborhood b a
  filter_upwards [ball_mem_nhds x p] with y hy m using
    ⟨K,k,t,d _ a (by rwa [dist_self]),d y m hy⟩

@[expose] public def punct (p : ℂ) (R : ℝ) := ball p R \ {p}

public structure Window (c z p : ℂ) (G H : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  cont : ∀ w ∈ ball p R, ContinuousAt G w ∧ ContinuousAt H w
  stay : ∀ w ∈ punct p R, w ∈ body c → G w ∈ body c ∧ G w ∈ punct p R
  exit : ∀ w ∈ punct p R, w ∈ body c → H w ∈ body c ∧ H w ∈ ({z} : Set ℂ)ᶜ

public lemma window (h : c ∈ M) (g : Inverse c p p n G) (f : Inverse c z p i H)
    (v : 0 < L) (d : ∀ x ∈ ball p L, ∀ y ∈ ball p L,
      4 * dist x y ≤ dist (point c x n) (point c y n)) :
    ∃ R, Window c z p G H R := by
  obtain ⟨R,q,a⟩ := Metric.mem_nhds_iff.mp
    ((g.back h).and ((f.back h).and (g.basin v d)))
  refine ⟨R,q,fun w t ↦ ⟨(a t).1.1,(a t).2.1.1⟩,?_,?_⟩
  · rintro w ⟨m,l⟩ k
    exact ⟨(a m).1.2.1 k,mem_ball.mpr ((a m).2.2.trans_lt m),(a m).1.2.2 l⟩
  · rintro w ⟨m,l⟩ k
    exact ⟨(a m).2.1.2.1 k,(a m).2.1.2.2 l⟩

public lemma Window.link (m : Window c z p G H R) (j : ℕ) (l : Link c (punct p R) x y) :
    Link c {z}ᶜ (H (G^[j] x)) (H (G^[j] y)) := by
  have u (k : ℕ) : Link c (punct p R) (G^[k] x) (G^[k] y) := by
    induction k with
    | zero => exact l
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact ih.map (fun w t ↦ (m.cont w t.1).1) m.stay
  exact (u j).map (fun w t ↦ (m.cont w t.1).2) m.exit

end
end MandelbrotArea.Periods.Renorm.Julia
