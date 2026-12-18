module

public import MandelbrotArea.JuliaTransfer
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
# Uniform annular estimates for the two local inverses

One annulus joins the initial inverse to the ordinary projection.
A second joins consecutive return inverses at the periodic point.
They are chosen in this order so that the latter can be much smaller.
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

@[expose] public def band (z : ℂ) (a b : ℝ) := {x | a ≤ dist x z ∧ dist x z ≤ b}

public lemma band_closed (z a b) : IsClosed (band z a b) :=
  (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)

public lemma punct_open (p R) : IsOpen (punct p R) := isOpen_ball.sdiff isClosed_singleton

public lemma local_ball {P : ℂ → ℂ → Prop}
    (u : ∀ᶠ w : ℂ × ℂ in 𝓝 (c,z), P w.1 w.2) (p : 0 < B) :
    ∃ a, 0 < a ∧ 2*a < B ∧ ∀ᶠ b in 𝓝 c, ∀ y ∈ closedBall z (2*a), P b y := by
  obtain ⟨r,d,m⟩ := Metric.mem_nhds_iff.mp u
  let a := min r B / 4
  have t : 2*a < min r B := by unfold a; linarith [lt_min d p]
  refine ⟨a,by unfold a; positivity,(lt_min_iff.mp t).2,?_⟩
  filter_upwards [ball_mem_nhds c d] with b v y k
  exact m (show (b,y) ∈ ball (c,z) r by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt v ((mem_closedBall.mp k).trans_lt (lt_min_iff.mp t).1))

@[expose] public def Valid (c : ℂ) (i : ℕ) (H : ℂ → ℂ) (x : ℂ) :=
  H (point c x i) = x ∧ ContinuousAt H (point c x i) ∧
    ∀ᶠ y in 𝓝 (point c x i), y ∈ body c → H y ∈ body c

public lemma Inverse.valid (f : Inverse c z p i H) (h : c ∈ M) (l : point c z i = p) :
    ∀ᶠ x in 𝓝 z, Valid c i H x := by
  have d := (cont_point c i).tendsto z
  rw [l] at d
  have u := f.back h
  filter_upwards [f.left,d.eventually u.eventually_nhds] with x t k
  exact ⟨t,k.self_of_nhds.1,k.mono fun _ b ↦ b.2.1⟩

public lemma Data.outer (d : Data c z p i n) (h : c ∈ M) (f : Inverse c z p i H)
    (r : 0 < R) (l : 0 < B) :
    ∃ a : ℝ, 0 < a ∧ 2*a < B ∧
      (∀ x ∈ closedBall z (2*a), Valid c i H x) ∧
      ∀ᶠ w in 𝓝 c, ∀ x ∈ closedBall z (2*a),
        dist (point w x i) p < R ∧ point w (quad w x) n ≠ quad w x := by
  have t := (point_continuous i).tendsto (c,z)
  change Tendsto _ _ (𝓝 (point c z i)) at t
  rw [d.arrive] at t
  have v : Continuous (fun w : ℂ × ℂ ↦ quad w.1 w.2) := point_continuous 1
  have o := isOpen_ne_fun ((point_continuous n).comp (continuous_fst.prodMk v)) v
  obtain ⟨a,b,u,k⟩ := local_ball
    (P:=fun w x ↦ Valid c i H x ∧ dist (point w x i) p < R ∧
      point w (quad w x) n ≠ quad w x)
    (((continuous_snd.tendsto (c,z)).eventually (f.valid h d.arrive)).and
      ((t.eventually (isOpen_ball.eventually_mem (mem_ball_self r))).and
        (o.eventually_mem (d.marked.2 n d.pos)))) l
  refine ⟨a,b,u,fun x m ↦ (k.self_of_nhds x m).1,?_⟩
  filter_upwards [k] with w q x m using (q x m).2

public lemma gap (f : Inverse c z p i H) (o : 0 < a)
    (h : ∀ x ∈ closedBall z (2*a), Valid c i H x) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ w in 𝓝 c, ∀ x ∈ band z a (2*a), b < dist (point w x i) p := by
  have u := (isCompact_closedBall z (2*a)).of_isClosed_subset (band_closed z a (2*a))
    (fun _ t ↦ t.2)
  have v (x) (m : x ∈ band z a (2*a)) : 0 < dist (point c x i) p := by
    apply dist_pos.mpr
    intro r
    have d := (h x m.2).1
    rw [r,f.center] at d
    exact (o.trans_le m.1).ne (by rw [d,dist_self])
  obtain ⟨b,t,w⟩ := u.exists_forall_le' ((cont_point c i).dist continuous_const).continuousOn v
  let U := {q : ℂ × ℂ | b/2 < dist (point q.1 q.2 i) p}
  have j : IsOpen U :=
    isOpen_lt continuous_const ((point_continuous i).dist continuous_const)
  have m : {c} ×ˢ band z a (2*a) ⊆ U := by
    rintro ⟨y,x⟩ ⟨s,r⟩
    change y = c at s
    subst y
    exact (half_lt_self t).trans_le (w _ r)
  obtain ⟨A,C,o,_,l,q,g⟩ := generalized_tube_lemma isCompact_singleton u j m
  refine ⟨b/2,half_pos t,?_⟩
  filter_upwards [o.mem_nhds (l (mem_singleton c))] with w p x t using
    g (show (w,x) ∈ A ×ˢ C from ⟨p,q t⟩)

end
end MandelbrotArea.Periods.Renorm.Julia
