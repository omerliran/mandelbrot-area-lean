module

public import MandelbrotArea.GeometricPeriod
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
# Shorter cycles throughout an attracting component are repelling

An exact neutral cycle can be perturbed to an attracting cycle
by the local regularity of the two marked equations. This gives
the strict inequality without a Fatou flower theorem.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {m n q : ℕ} {c p : ℂ}

public lemma Orbit.invertible (h : Orbit c p (n+1)) (e : ExactMark c p (n+1)) :
    Bijective (fderiv ℂ (cycleSystem n) (c,p)) := by
  by_cases a : mulAt c p (n+1) = 1
  · exact h.parabolic_regular a e.2
  exact h.regular a

public lemma Orbit.approximate (h : Orbit c p m) (e : ExactMark c p m) :
    c ∈ closure (test m) := by
  obtain _ | n := m
  · exact (Nat.lt_irrefl 0 h.pos).elim
  let b := mulAt c p (n+1)
  have r := h.invertible e
  have l : cycleSystem n (c,p) = (0,b) :=
    Prod.ext (sub_eq_zero.mpr ((state _ _ _).1.trans h.periodic)) rfl
  obtain ⟨g,a,g0,_,t⟩ := chart (cycleSystem_analytic n _) l
    (fun z hz ↦ r.1 (hz.trans (map_zero _).symm))
  have v : b ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr h.unit.le
  have j : Tendsto (fun u ↦ (g u).1) (𝓝 b) (𝓝 c) :=
    (show (g b).1 = c from congrArg Prod.fst g0) ▸ a.continuousAt.fst
  apply mem_closure_iff_frequently.mpr
  apply j.frequently
  apply ((mem_closure_iff_frequently.mp v).and_eventually t).mono
  rintro z ⟨u,w⟩
  exact mem_test.mpr ⟨(g z).2,in_target.mp (by
    change cycleSystem n (g z) ∈ targetDisk
    rw [w]
    exact ⟨rfl,mem_ball_zero_iff.mp u⟩)⟩

public lemma in_M (h : c ∈ layer q) : c ∈ M := by
  obtain ⟨a,l⟩ := mem_test.mp h.1
  exact l.mem

public theorem shorter_repels (h : c ∈ layer q) (u : 0 < m) (v : m < q)
    (t : point c p m = p) : 1 < ‖mulAt c p m‖ := by
  have per : IsPeriodicPt (quad c) m p := t
  let i := minimalPeriod (quad c) p
  have l : 0 < i := per.minimalPeriod_pos u
  have w : i < q := (per.minimalPeriod_le u).trans_lt v
  have ex : ExactMark c p i := by
    refine ⟨isPeriodicPt_minimalPeriod _ _,fun j hj x e ↦ ?_⟩
    have y : IsPeriodicPt (quad c) j p := e
    exact x.not_ge (y.minimalPeriod_le hj)
  have y : c ∉ closure (test i) := by
    intro z
    obtain ⟨_,s,k⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
      ((isOpen_layer q).eventually_mem h)).exists
    exact (mem_layer.mp k).2 i w s
  have j : 1 < ‖mulAt c p i‖ := by
    rcases lt_trichotomy ‖mulAt c p i‖ 1 with b|b|b
    · exact (y (subset_closure (show c ∈ test i from
        ⟨p,(state _ _ _).1.trans ex.1,b⟩))).elim
    · exact (y (Orbit.approximate ⟨in_M h,l,ex.1,b⟩ ex)).elim
    · exact b
  obtain ⟨k,rfl⟩ := per.minimalPeriod_dvd
  rw [weight_pow ex.1,norm_pow]
  exact one_lt_pow₀ j (Nat.pos_of_mul_pos_left u).ne'

public lemma layer_graph (a : ↑centers) {z : ℂ} (t : z ∈ ball (0:ℂ) 1) :
    (inverseBranch a).g z ∈ layer (index a+1) := by
  rw [show index a+1 = period (componentOf a) from Nat.sub_add_cancel (period_pos _)]
  exact period_spec _ ((inverseBranch a).image (center_mem a) (mem_image_of_mem _ t))

end NeutralCycle

end
end MandelbrotArea.Periods
