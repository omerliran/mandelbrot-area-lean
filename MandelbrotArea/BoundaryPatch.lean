module

public import MandelbrotArea.EscapeComparison
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Placing the two test points in an arbitrary boundary neighborhood
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

public lemma inner_disk (h : a ∈ frontier M) (p : 0 < R) :
    ∃ x ∈ ball a R, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ attracting \ centers := by
  obtain ⟨b,m,d⟩ := Metric.mem_closure_iff.mp (boundary_centers h) _ p
  let u : ↑centers := ⟨b,m⟩
  have o := component_open (componentOf u).property
  have z : b ∈ (componentOf u).val ∩ ball a R :=
    ⟨center_mem u,mem_ball.mpr ((dist_comm b a).trans_lt d)⟩
  have l : ∀ᶠ x in 𝓝[≠] b, x ∈ (componentOf u).val ∩ ball a R :=
    eventually_nhdsWithin_of_eventually_nhds ((o.inter isOpen_ball).eventually_mem z)
  obtain ⟨x,⟨hx,v⟩,f⟩ := (l.and self_mem_nhdsWithin).exists
  obtain ⟨r,y,t⟩ := Metric.mem_nhds_iff.mp
    ((o.inter (isClosed_singleton (x:=b)).isOpen_compl).mem_nhds ⟨hx,f⟩)
  refine ⟨x,v,r,y,fun w hw ↦ ⟨connectedComponentIn_subset _ u.val (t hw).1,?_⟩⟩
  intro e
  have q : (⟨w,e⟩ : ↑centers) = u := center_bijection.injective
    (Subtype.ext (connectedComponentIn_eq (t hw).1).symm)
  exact (t hw).2 (congrArg Subtype.val q)

public theorem patch (h : a ∈ frontier M) {ε : ℝ} (p : 0 < ε) :
    ∃ x z R r A m, Patch x z R r A m ∧ ball x R ⊆ ball a ε := by
  let R := min 1 (ε/2)
  have q : 0 < R := lt_min one_pos (half_pos p)
  have y : 0 < R/32 := by positivity
  obtain ⟨x,hx,s,y₁,v⟩ := inner_disk h y
  have w := v (mem_ball_self y₁)
  obtain ⟨d,u,l⟩ := lower w.1 w.2
  have b : a ∈ closure Mᶜ := by rw [closure_compl]; exact h.2
  obtain ⟨z,e,t⟩ := Metric.mem_closure_iff.mp b _ y
  have zx : z ∈ ball x (R/8) := mem_ball.mpr (by
    linarith [dist_triangle_left z x a,mem_ball.mp hx,dist_comm a x])
  have o (c) (hc : c ∈ ball x R) : ‖c‖ ≤ 3 := by
    have a : ‖x‖ ≤ 2 := critical_bound (all_subset w.1) 0
    have j := mem_ball.mp hc
    rw [dist_eq_norm] at j
    linarith [norm_sub_norm_le c x,show R ≤ 1 from min_le_left _ _]
  obtain ⟨m,g⟩ := escape (o _ (ball_subset_ball (by linarith : R/8 ≤ R) zx)) e
  let r := min (s/2) R
  have r₁ : 0 < r := lt_min (half_pos y₁) q
  have r₂ : r ≤ s/2 := min_le_left _ _
  let A := 1+|Real.log (min d r)|
  have hA : 0 < A := by unfold A; positivity
  have tA : Real.exp (-A) ≤ min d r := by
    refine le_trans ?_ (Real.exp_log (lt_min u r₁)).le
    rw [Real.exp_le_exp]
    unfold A
    linarith [neg_le_abs (Real.log (min d r))]
  refine ⟨x,z,R,r,A,m,⟨r₁,min_le_right _ _,hA,o,?_,fun n k ↦ tA.trans
    ((min_le_left _ _).trans (l n k)),?_,zx,g⟩,ball_subset_ball' ?_⟩
  · exact fun c hc ↦ all_subset (v (ball_subset_ball (by linarith : r ≤ s) hc)).1
  · intro c hc b n k l₁ u₁
    refine tA.trans ((min_le_right _ _).trans (le_of_not_gt fun e₁ ↦ ?_))
    have bx : b ∈ ball x s := mem_ball.mpr (by
      linarith [dist_triangle b c x,mem_ball.mp hc,dist_comm b c])
    exact (v bx).2 (in_center (v bx).1 l₁ u₁)
  · linarith [mem_ball.mp hx,show R ≤ ε/2 from min_le_right _ _]

end
end MandelbrotArea.Periods.CenterCount
