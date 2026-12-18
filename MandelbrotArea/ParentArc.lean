module

public import MandelbrotArea.SatelliteCenter
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log

/-!
# Identifying the parent of a period drop

The short multiplier path agrees with the inverse multiplier of
an actual component, by persistence of exactness and uniqueness
of an attracting multiplier in that period.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {f : ℂ → ℂ × ℂ} {b c p : ℂ} {m k : ℕ}

public lemma exact_nearby (s : ExactMark c p m) :
    ∀ᶠ x in 𝓝 (c,p), point x.1 x.2 m = x.2 → ExactMark x.1 x.2 m := by
  have t : ∀ᶠ x in 𝓝 (c,p), ∀ i ∈ Ioo 0 m, move i x ≠ x.2 := by
    rw [eventually_all_finite (finite_Ioo _ _)]
    intro i h
    have y : Continuous (move i) :=
      continuous_iff_continuousAt.mpr fun _ ↦ (an_move _ _).continuousAt
    exact (isOpen_ne_fun y continuous_snd).eventually_mem (s.2 i h.1 h.2)
  exact t.mono fun _ h u ↦ ⟨u,fun i d e ↦ h i ⟨d,e⟩⟩

public lemma exact_layer (s : ExactMark c p m) (h : ‖mulAt c p m‖ < 1) :
    c ∈ layer m := by
  exact mem_of_mem_nhds (exact_return_nhds ((state _ _ _).1.trans s.1) h
    (fun i hi u e ↦ s.2 i hi u ((state _ _ _).1.symm.trans e)))

public lemma exact_component (s : ExactMark c p m) (h : ‖mulAt c p m‖ < 1) :
    ∃ U : ↑components, period U = m ∧ c ∈ U.val := by
  have y := exact_layer s h
  have t : c ∈ attracting := mem_iUnion.mpr ⟨m,y.1⟩
  rw [← components_cover] at t
  obtain ⟨U,hU⟩ := mem_iUnion.mp t
  exact ⟨U,Classical.byContradiction fun v ↦ disjoint_left.mp (layer_disjoint v) (period_spec U hU) y,hU⟩

public lemma inner_value (U : ↑components) (l : period U = m) (q : c ∈ U.val)
    (e : point c p m = p) (t : mulAt c p m = b) (v : b ∈ ball (0:ℂ) 1) :
    c = Dirichlet.g U b := by
  have r : index (central U)+1 = m := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos U),l]
  have j := q
  rw [← Dirichlet.image] at j
  obtain ⟨u,s,y⟩ := j
  rw [← r] at t e
  have w : Attracts c p (index (central U)+1) :=
    ⟨Nat.succ_pos _,e,_,(state _ _ _).2,by
      have l := mem_ball_zero_iff.mp v
      rw [← t] at l
      exact l⟩
  rw [← y] at t w
  obtain ⟨z,hz⟩ := (inverseBranch (central U)).multiplier s
  have e : u = b := hz.symm.trans ((same_multiplier z w).trans t)
  exact y.symm.trans (congrArg _ e)

public theorem Drop.parent (h : Drop a c p m k) (u : ShortPath c p m f) :
    ∃ U r, period U = m ∧ Arc U (mulAt c p m) r (proj f) := by
  let b := mulAt c p m
  have l : Tendsto f (𝓝 b) (𝓝 (c,p)) := u.base ▸ u.an.continuousAt
  obtain ⟨s,y,w⟩ := Metric.eventually_nhds_iff.mp (u.an.eventually_analyticAt.and
    (u.eq.and (l.eventually (exact_nearby h.exact))))
  let r := min s 1
  have v : 0 < r := lt_min y zero_lt_one
  have g (z) (hz : z ∈ ball b r) := w ((mem_ball.mp hz).trans_le (min_le_left _ _))
  have t : b ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr h.unit.le
  obtain ⟨z,hz,z0⟩ := ((mem_closure_iff_frequently.mp t).and_eventually
    (ball_mem_nhds b v)).exists
  obtain ⟨_,⟨j,d⟩,i⟩ := g z z0
  obtain ⟨U,per,inU⟩ := exact_component (i j) (by rw [d]; exact mem_ball_zero_iff.mp hz)
  have an : AnalyticOnNhd ℂ (proj f) (ball b r) := fun x hx ↦ analyticAt_fst.comp (g x hx).1
  refine ⟨U,r,per,h.unit,v,min_le_right _ _,an,?_,?_⟩
  · apply (an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((inverseBranch (central U)).analytic.mono inter_subset_right)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (show z ∈ _ from ⟨z0,hz⟩)
    filter_upwards [isOpen_ball.eventually_mem z0,isOpen_ball.eventually_mem hz,
      (an z z0).continuousAt.eventually ((component_open U.property).eventually_mem inU)]
      with x hx kx ux
    have q := (g x hx).2.1
    exact inner_value U per ux q.1 q.2 kx
  · intro x hx
    have q := (g x hx).2.1
    refine ⟨(f x).2,?_⟩
    rw [per,cycleSystem,Nat.sub_add_cancel h.positive]
    exact Prod.ext (sub_eq_zero.mpr ((state _ _ _).1.trans q.1)) q.2

end NeutralCycle

end
end MandelbrotArea.Periods
