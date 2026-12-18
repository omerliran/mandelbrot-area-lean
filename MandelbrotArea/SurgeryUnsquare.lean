module

public import MandelbrotArea.SurgeryTerminal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Uniformly lifting small variations across critical points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

/-- Inverse square control for a continuous lift. No separation from
the critical point, choice of principal root, or injectivity required. -/
public theorem unsquare (h : IsPreconnected S) (u : x ∈ S)
    (g : ContinuousOn f S) (q : f x = a) (e : 0 < ε)
    (b : ∀ z ∈ S, ‖(f z)^2-a^2‖ < (ε/4)^2) (v : w ∈ S) :
    dist (f w) a < ε := by
  have l := show 0 < ε/4 by positivity
  have t (z) (m : z ∈ S) (r : ε/4 ≤ dist (f z) a) :
      dist (f z) (-a) < ε/4 := by
    by_contra! d
    have k := mul_le_mul r d l.le (dist_nonneg)
    rw [dist_eq_norm,dist_eq_norm,sub_neg_eq_add,← norm_mul,show (f z-a)*(f z+a)=(f z)^2-a^2 by ring,← sq] at k
    exact (b z m).not_ge k
  by_contra! k
  have j : ε/4 ≤ dist (f w) a := by linarith
  obtain ⟨z,m,d⟩ := h.intermediate_value (f:=fun y ↦ dist (f y) a) u v (by
    simp only [dist_eq_norm]
    exact (g.sub continuousOn_const).norm)
    (show ε/4 ∈ Icc (dist (f x) a) (dist (f w) a) by rw [q,dist_self]; exact ⟨l.le,j⟩)
  change dist (f z) a = ε/4 at d
  linarith only [l,d,k,t z m d.ge,t w v j,dist_triangle_right (f w) (f z) (-a),
    dist_triangle (f w) (f z) a]

public lemma unsquare_phase (t : diskAt f c n B) (p : 0 ≤ s) (l : s < 1) (e : 0 < ε)
    (b : MapsTo f (ball 0 1) (ball c ((ε/4)^2/2)))
    (h : ∀ w, ‖w‖ ≤ s → dist (critical (j+1) (f w)) (critical (j+1) c) < (ε/4)^2/2)
    (v : ‖w‖ ≤ s) : dist (critical j (f w)) (critical j c) < ε := by
  have g : ContinuousOn (phase j f) (closedBall 0 s) :=
    fun z m ↦ (phase_analytic (t.analytic z (closedBall_subset_ball l m)) j).continuousAt.continuousWithinAt
  refine unsquare (f:=phase j f) (x:=0) (w:=w) (convex_closedBall _ _).isPreconnected (mem_closedBall_self p)
    g (by simp only [phase,t.2.2.1]) e ?_ (mem_closedBall_zero_iff.mpr v)
  intro z m
  have a : (phase j f z)^2-(critical j c)^2 =
      (critical (j+1) (f z)-critical (j+1) c)-(f z-c) := by
    simp only [phase,critical]
    ring
  rw [a]
  apply (norm_sub_le _ _).trans_lt
  rw [← dist_eq_norm,← dist_eq_norm]
  linarith only [h _ (mem_closedBall_zero_iff.mp m),mem_ball.mp (b (closedBall_subset_ball l m))]

end
end MandelbrotArea.Periods.Surgery
