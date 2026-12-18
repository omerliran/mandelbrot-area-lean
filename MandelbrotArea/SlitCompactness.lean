module

public import MandelbrotArea.OmittedGrowth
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Compactness for univalent maps omitting zero

A boundedness estimate on each smaller disk gives equicontinuity
there. A single ultrafilter gives simultaneous pointwise convergence.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


variable {ι : Type} {F : ι → ℂ → ℂ} {l : Filter ι}

public lemma cluster (L : Ultrafilter ι) (v : ι → ℂ)
    (h : ∀ i, ‖v i‖ ≤ M) : ∃ x, Tendsto v (L:Filter ι) (𝓝 x) := by
  have a : closedBall (0:ℂ) M ∈ L.map v :=
    Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun i ↦ mem_closedBall_zero_iff.mpr (h i))
  obtain ⟨x,_,t⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ a
  rw [Ultrafilter.coe_map] at t
  exact ⟨x,t⟩

public lemma equi (h : ‖x‖ < 1) (p : 0 < ε) :
    ∃ S ∈ 𝓝 x, S ⊆ ball (0:ℂ) 1 ∧ ∀ f, Slit f → ∀ y ∈ S, dist (f y) (f x) ≤ ε := by
  let r := (1-‖x‖)/2
  let M := 2*stretch (‖x‖+r)
  have a : 0 < r := by unfold r; linarith
  have b : ‖x‖+r < 1 := by unfold r; linarith
  have q (y) (t : y ∈ ball x r) : ‖y‖ ≤ ‖x‖+r := by
    have A := dist_triangle y x (0:ℂ)
    rw [dist_zero_right,dist_zero_right] at A
    linarith [mem_ball.mp t]
  have sub : ball x r ⊆ ball (0:ℂ) 1 :=
    fun y t ↦ mem_ball_zero_iff.mpr ((q y t).trans_lt b)
  have v : ∀ᶠ y in 𝓝 x, M/r * dist y x < ε :=
    (continuous_const.mul (continuous_id'.dist continuous_const)).continuousAt
      (gt_mem_nhds (by simpa using p : M/r * dist x x < ε))
  refine ⟨ball x r ∩ {y | M/r*dist y x < ε},inter_mem (ball_mem_nhds _ a) v,
    inter_subset_left.trans sub,?_⟩
  intro f u y m
  have d : DifferentiableOn ℂ f (ball x r) := u.ana.differentiableOn.mono sub
  have g (z) (l : z ∈ ball x r) : ‖f z‖ ≤ stretch (‖x‖+r) :=
    (u.up (mem_ball_zero_iff.mp (sub l))).trans (stretch_mono (norm_nonneg _) (q _ l) b)
  have e : MapsTo f (ball x r) (closedBall (f x) M) := by
    intro w k
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by unfold M; linarith [g _ k,g _ (mem_ball_self a)])
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball d e m.1).trans
    (show M/r * dist y x < ε from m.2).le

public lemma slit_limit [l.NeBot] (h : ∀ i, Slit (F i))
    (t : ∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun i ↦ F i z) l (𝓝 (g z))) :
    TendstoLocallyUniformlyOn F g l (ball 0 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε p x v
  have q : 0 < ε/4 := by positivity
  obtain ⟨S,m,u,e⟩ := equi (mem_ball_zero_iff.mp v) q
  refine ⟨S,mem_nhdsWithin_of_mem_nhds m,?_⟩
  have a := t x (mem_ball_zero_iff.mp v)
  filter_upwards [Metric.tendsto_nhds.mp a _ q] with i r
  intro y k
  have b := t y (mem_ball_zero_iff.mp (u k))
  have c : dist (g y) (g x) ≤ ε/4 :=
    le_of_tendsto (b.dist a) (Eventually.of_forall fun j ↦ e _ (h j) y k)
  linarith [dist_triangle (g y) (g x) (F i y),dist_triangle (g x) (F i x) (F i y),
    dist_comm (g x) (F i x),dist_comm (F i x) (F i y),e _ (h i) y k]

public lemma compact_slit (L : Ultrafilter ι) (h : ∀ i, Slit (F i)) :
    ∃ g, AnalyticOnNhd ℂ g (ball 0 1) ∧
      ∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun i ↦ F i z) (L:Filter ι) (𝓝 (g z)) := by
  have b (z : ℂ) : ∃ y, ‖z‖ < 1 → Tendsto (fun i ↦ F i z) (L:Filter ι) (𝓝 y) := by
    by_cases p : ‖z‖ < 1
    · obtain ⟨x,d⟩ := cluster L (fun i ↦ F i z) (fun i ↦ (h i).up p)
      exact ⟨x,fun _ ↦ d⟩
    exact ⟨0,fun t ↦ (p t).elim⟩
  choose g q using b
  have u := slit_limit h q
  have d := u.differentiableOn (Eventually.of_forall fun i ↦
    (h i).ana.differentiableOn) isOpen_ball
  exact ⟨g,d.analyticOnNhd isOpen_ball,q⟩

end
end MandelbrotArea.Univalent
