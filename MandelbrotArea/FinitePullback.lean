module

public import MandelbrotArea.PositiveCrossing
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
import Ray.Analytic.Log

/-!
# A disk with no other postcritical values

The inverse branch along a finite noncritical orbit can always be
continued on the starting disk. Forward invariance is what prevents
the pullback from acquiring another marked value.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Transverse

public structure Marked (c : ℂ) (S : Set ℂ) : Prop where
  finite : S.Finite
  first : c ∈ S
  forward : MapsTo (quad c) S S
  small : ‖c‖ ≤ 2

public structure Sheet (S : Set ℂ) (y : ℂ) (R : ℝ) (g : ℂ → ℂ) : Prop where
  pos : 0 < R
  base : g 0 = y
  analytic : AnalyticOnNhd ℂ g (ball 0 R)
  bounded : ∀ z ∈ ball (0:ℂ) R, ‖g z‖ ≤ 4
  avoids : ∀ z ∈ ball (0:ℂ) R, g z ∈ S → z = 0

variable {c x y : ℂ} {S : Set ℂ} {R : ℝ} {g : ℂ → ℂ} {n : ℕ}

public lemma Marked.begin (h : Marked c S) (a : ‖y‖ ≤ 2) :
    ∃ R, Sheet S y R (fun z ↦ y+z) := by
  have cont : ContinuousAt (fun z : ℂ ↦ y+z) 0 := continuousAt_const.add continuousAt_id
  have e : ∀ᶠ z : ℂ in 𝓝 0, y+z ∈ (S \ {y})ᶜ :=
    cont.eventually ((h.finite.sdiff.isClosed.isOpen_compl).eventually_mem (by simp))
  obtain ⟨r,p,t⟩ := Metric.eventually_nhds_iff_ball.mp
    (e.and (ball_mem_nhds (0:ℂ) one_pos))
  refine ⟨r,p,add_zero _,fun _ _ ↦ analyticAt_const.add analyticAt_id,fun z hz ↦ ?_,?_⟩
  · exact (norm_add_le _ _).trans (by linarith [mem_ball_zero_iff.mp (t z hz).2])
  · intro z hz b
    have k : y+z ∈ ({y} : Set ℂ) := by
      by_contra d
      exact (t z hz).1 ⟨b,d⟩
    simpa using k

public lemma Sheet.bound (h : Sheet S y R g) : ‖deriv g 0‖ ≤ 8/R := by
  have a : MapsTo g (ball 0 R) (closedBall (g 0) 8) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans
      (by linarith [h.bounded z hz,h.bounded 0 (mem_ball_self h.pos)])
  exact Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun z hz ↦ (h.analytic z hz).differentiableAt.differentiableWithinAt) a h.pos

public lemma Marked.pull (h : Marked c S) (q : Sheet S (quad c x) R g) (p : x ≠ 0) :
    ∃ f, Sheet S x R f ∧ ∀ z ∈ ball (0:ℂ) R, quad c (f z) = g z := by
  have b : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self q.pos
  have d : AnalyticOnNhd ℂ (fun z ↦ g z-c) (ball 0 R) :=
    fun z hz ↦ (q.analytic _ hz).sub analyticAt_const
  have u (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : g z-c ≠ 0 := by
    intro e
    have t := q.avoids _ hz ((sub_eq_zero.mp e).symm ▸ h.first)
    rw [t,q.base,quad,add_sub_cancel_right] at e
    exact pow_ne_zero 2 p e
  obtain ⟨f,a,_,l⟩ := d.exists_root u (by decide : 2 ≠ 0)
  have v : x^2 = f 0^2 := by simpa only [q.base,quad,add_sub_cancel_right] using l 0 b
  obtain ⟨w,k,s,t⟩ : ∃ w : ℂ → ℂ, w 0 = x ∧ AnalyticOnNhd ℂ w (ball 0 R) ∧
      ∀ z ∈ ball (0:ℂ) R, w z ^ 2 = g z-c := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp v with e|e
    · exact ⟨f,e.symm,a,fun z hz ↦ (l z hz).symm⟩
    · exact ⟨-f,e.symm,fun z hz ↦ (a z hz).neg,
        fun z hz ↦ by rw [Pi.neg_apply,neg_sq,← l _ hz]⟩
  have eq (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : quad c (w z) = g z := by
    rw [quad,t _ hz,sub_add_cancel]
  refine ⟨w,⟨q.pos,k,s,fun z hz ↦ ?_,fun z hz e ↦ q.avoids _ hz (by rw [← eq z hz]; exact h.forward e)⟩,eq⟩
  have r : ‖w z‖^2 ≤ 4+2 := by
    rw [← norm_pow,t _ hz]
    exact (norm_sub_le _ _).trans (add_le_add (q.bounded _ hz) h.small)
  nlinarith

public lemma Marked.iterates (h : Marked c S) (q : Sheet S ((quad c)^[n] x) R g)
    (p : ∀ i < n, (quad c)^[i] x ≠ 0) :
    ∃ f, Sheet S x R f ∧ ∀ z ∈ ball (0:ℂ) R, (quad c)^[n] (f z) = g z := by
  induction n generalizing g with
  | zero => exact ⟨g,q,fun _ _ ↦ rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply'] at q
    obtain ⟨w,b,e⟩ := h.pull q (p n (by omega))
    obtain ⟨f,k,t⟩ := ih b (fun i hi ↦ p _ (by omega))
    exact ⟨f,k,fun z hz ↦ by rw [iterate_succ_apply',t z hz,e z hz]⟩

end Transverse

end
end MandelbrotArea.Periods.Renorm
