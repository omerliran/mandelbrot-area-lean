module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normal families with eventual bounds on compact subsets

An ultrafilter gives simultaneous pointwise limits. A local Schwarz
estimate upgrades them to locally uniform convergence. Differentiation
is performed separately on each disk of eventual analyticity.
-/

open Set Filter Function Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

/-- A bounded family has a common modulus of continuity at the center. -/
private lemma disk_estimate {f : ℂ → ℂ} {x y : ℂ} {r C : ℝ}
    (p : 0 < r) (d : DifferentiableOn ℂ f (ball x r))
    (b : ∀ z ∈ ball x r, ‖f z‖ ≤ C) (hy : y ∈ ball x r) :
    dist (f y) (f x) ≤ 2*C/r * dist y x := by
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball d ?_ hy
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith only [b z hz, b x (mem_ball_self p)])

/-- On an arbitrary open set, eventual analyticity and a common bound on
each compact subset suffice. The eventual set of indices can depend on
the compact subset. The same ultrafilter works for the derivatives. -/
public theorem montel {ι : Type*} (U : Ultrafilter ι) {V : Set ℂ} {F : ι → ℂ → ℂ}
    (op : IsOpen V)
    (data : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∃ C : ℝ, ∀ᶠ i in (U : Filter ι),
      AnalyticOnNhd ℂ (F i) K ∧ ∀ x ∈ K, ‖F i x‖ ≤ C) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f V ∧
      TendstoLocallyUniformlyOn F f (U : Filter ι) V ∧
      TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) (U : Filter ι) V := by
  have disk (x : ℂ) (hx : x ∈ V) :
      ∃ r > 0, ball x r ⊆ V ∧ ∃ C : ℝ, ∀ᶠ i in (U : Filter ι),
        DifferentiableOn ℂ (F i) (ball x r) ∧ ∀ z ∈ ball x r, ‖F i z‖ ≤ C := by
    obtain ⟨r,p,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
    obtain ⟨C,b⟩ := data _ (isCompact_closedBall x r) sub
    refine ⟨r,p,ball_subset_closedBall.trans sub,C,?_⟩
    filter_upwards [b] with i h
    exact ⟨h.1.differentiableOn.mono ball_subset_closedBall,
      fun _ hz ↦ h.2 _ (ball_subset_closedBall hz)⟩
  have pointwise (x : ℂ) : ∃ y, x ∈ V → Tendsto (fun i ↦ F i x) (U : Filter ι) (𝓝 y) := by
    by_cases hx : x ∈ V
    · obtain ⟨r,p,_,C,b⟩ := disk x hx
      have m : closedBall (0 : ℂ) C ∈ U.map (fun i ↦ F i x) :=
        Ultrafilter.mem_map.mpr (b.mono fun _ h ↦
          mem_closedBall_zero_iff.mpr (h.2 x (mem_ball_self p)))
      obtain ⟨y,_,t⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ m
      rw [Ultrafilter.coe_map] at t
      exact ⟨y,fun _ ↦ t⟩
    exact ⟨0,fun h ↦ (hx h).elim⟩
  choose f lim using pointwise
  have convergence : TendstoLocallyUniformlyOn F f (U : Filter ι) V := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε ep x hx
    obtain ⟨r,p,sub,C,b⟩ := disk x hx
    have e : 0 < ε/4 := by positivity
    have small : ∀ᶠ y in 𝓝 x, 2*C/r * dist y x < ε/4 :=
      (continuous_const.mul (continuous_id'.dist continuous_const)).continuousAt
        (gt_mem_nhds (by simpa using e : 2*C/r * dist x x < ε/4))
    refine ⟨ball x r ∩ {y | 2*C/r * dist y x < ε/4},
      mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ p) small), ?_⟩
    filter_upwards [b, Metric.tendsto_nhds.mp (lim x hx) _ e] with i h close y hy
    have move : dist (F i y) (F i x) ≤ ε/4 := (disk_estimate p h.1 h.2 hy.1).trans hy.2.le
    have limit : dist (f y) (f x) ≤ ε/4 := by
      apply le_of_tendsto ((lim y (sub hy.1)).dist (lim x hx))
      exact b.mono fun _ t ↦ (disk_estimate p t.1 t.2 hy.1).trans hy.2.le
    refine (dist_triangle4 (f y) (f x) (F i x) (F i y)).trans_lt ?_
    rw [dist_comm (f x) (F i x), dist_comm (F i x) (F i y)]
    linarith only [limit, close, move, ep]
  have regular (x : ℂ) (hx : x ∈ V) : AnalyticAt ℂ f x ∧ ∃ r > 0,
      TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) (U : Filter ι) (ball x r) := by
    obtain ⟨r,p,sub,_,b⟩ := disk x hx
    have d := b.mono fun _ h ↦ h.1
    have localLimit := convergence.mono sub
    exact ⟨(localLimit.differentiableOn d isOpen_ball).analyticOnNhd isOpen_ball x
      (mem_ball_self p), r, p, localLimit.deriv d isOpen_ball⟩
  refine ⟨f, fun x hx ↦ (regular x hx).1, convergence,
    op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_⟩
  intro x hx
  obtain ⟨r,p,t⟩ := (regular x hx).2
  exact isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp t x (mem_ball_self p)

end MandelbrotArea.Periods.Stationary
