module

public import MandelbrotArea.SlitCompactness
public import MandelbrotArea.ShieldCriterion
public import MandelbrotArea.Residual
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytic limits throughout an open subset of the filled Julia set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

/-- Uniform continuity estimate at a fixed point of an open set for
holomorphic maps of absolute value at most two. -/
public lemma small_motion (o : IsOpen U) (p : x ∈ U) (b : 0 < ε) :
    ∀ᶠ y in 𝓝 x, y ∈ U ∧
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ 2) →
        dist (f y) (f x) ≤ ε := by
  obtain ⟨r,a,t⟩ := Metric.isOpen_iff.mp o _ p
  have h : ∀ᶠ y in 𝓝 x, 4/r*dist y x < ε :=
    (continuous_const.mul (continuous_id'.dist continuous_const)).continuousAt
      (gt_mem_nhds (by simpa using b : 4/r*dist x x < ε))
  filter_upwards [ball_mem_nhds x a,h] with y v l
  refine ⟨t v,fun f u d ↦ ?_⟩
  have j : MapsTo f (ball x r) (closedBall (f x) 4) := by
    intro z e
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (d _ (t e)) (d _ p)).trans (by norm_num))
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball (u.mono t).differentiableOn j v).trans l.le

/-- A pointwise limit is analytic, and convergence also holds at
moving points with a limit in the domain. -/
public theorem family (L : Ultrafilter ι) (o : IsOpen U)
    (u : ∀ i, AnalyticOnNhd ℂ (Y i) U) (d : ∀ i z, z ∈ U → ‖Y i z‖ ≤ 2) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, ‖g z‖ ≤ 2) ∧
      (∀ z ∈ U, Tendsto (fun i ↦ Y i z) (L : Filter ι) (𝓝 (g z))) ∧
      ∀ z ∈ U, ∀ F : ι → ℂ, Tendsto F (L : Filter ι) (𝓝 z) →
        Tendsto (fun i ↦ Y i (F i)) (L : Filter ι) (𝓝 (g z)) := by
  have m (z : ℂ) : ∃ w, z ∈ U → Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 w) := by
    by_cases a : z ∈ U
    · obtain ⟨w,t⟩ := Univalent.cluster L (fun i ↦ Y i z) (fun i ↦ d i z a)
      exact ⟨w,fun _ ↦ t⟩
    exact ⟨0,fun b ↦ (a b).elim⟩
  choose g t using m
  refine ⟨g,?_,fun z e ↦ le_of_tendsto (t z e).norm (Eventually.of_forall fun i ↦ d i z e),
    t,?_⟩
  · have j : TendstoLocallyUniformlyOn Y g (L : Filter ι) U := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε p x v
      have q : 0 < ε/4 := by positivity
      let S := {y | y ∈ U ∧ ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f U →
        (∀ z ∈ U, ‖f z‖ ≤ 2) → dist (f y) (f x) ≤ ε/4}
      have m : S ∈ 𝓝 x := small_motion o v q
      refine ⟨S,mem_nhdsWithin_of_mem_nhds m,?_⟩
      filter_upwards [Metric.tendsto_nhds.mp (t x v) _ q] with i e
      intro y l
      have w (i) := l.2 _ (u i) (d i)
      have j := le_of_tendsto ((t y l.1).dist (t x v)) (Eventually.of_forall w)
      linarith only [dist_triangle (g y) (g x) (Y i y),
        dist_triangle (g x) (Y i x) (Y i y),dist_comm (g x) (Y i x),
        dist_comm (Y i x) (Y i y),w i,j,e,p]
    exact (j.differentiableOn (Eventually.of_forall fun i ↦ (u i).differentiableOn)
      o).analyticOnNhd o
  intro z v F r
  rw [Metric.tendsto_nhds]
  intro ε b
  have q := half_pos b
  filter_upwards [r.eventually (small_motion o v q),Metric.tendsto_nhds.mp (t z v) _ q] with i h e
  exact (dist_triangle _ (Y i z) _).trans_lt
    ((add_lt_add_of_le_of_lt (h.2 _ (u i) (d i)) e).trans_eq (add_halves ε))

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
