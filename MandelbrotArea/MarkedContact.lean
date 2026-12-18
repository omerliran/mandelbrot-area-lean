module

public import MandelbrotArea.ShortLift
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
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Matching an interior marking to the germ at the attachment

A point in the intersection selects the correct global lift. The
identity theorem on the intersection of two disks then removes all
dependence on that point.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {m k : ℕ} {c p : ℂ} {F : ℂ → ℂ} {S : ℂ → ℂ × ℂ}

public lemma AtRoot.glue (h : Drop a c p m k) (w : AtRoot a c p F)
    (b : AnalyticAt ℂ S 1) (e : ∀ᶠ t in 𝓝 1, system m (S t) = (0,F t)) :
    ∃ Z : ℂ → ℂ × ℂ, AnalyticOnNhd ℂ Z (ball 0 1) ∧ Z =ᶠ[𝓝 1] S ∧
      ∀ u ∈ ball (0:ℂ) 1, system m (Z u) = (0,(inverseBranch a).g u) := by
  classical
  obtain ⟨r,pr,_,_,j,_⟩ := w.extend h.limit h.at_one
  obtain ⟨s,ps,v⟩ := Metric.eventually_nhds_iff.mp
    (b.eventually_analyticAt.and (e.and (ball_mem_nhds 1 pr)))
  let D := ball (1:ℂ) s ∩ ball 0 1
  have i : IsOpen D := isOpen_ball.inter isOpen_ball
  have an : AnalyticOnNhd ℂ S D := fun _ h ↦ (v h.1).1
  have eq (u) (hu : u ∈ D) : system m (S u) = (0,(inverseBranch a).g u) := by
    obtain ⟨_,l,g⟩ := v hu.1
    rw [l,j ⟨g,hu.2⟩]
  have z : (1:ℂ) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr norm_one.le
  obtain ⟨t,ht,kt⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
    (ball_mem_nhds 1 ps)).exists
  have m0 : t ∈ D := ⟨kt,ht⟩
  obtain ⟨Y,ya,y0,ys⟩ := lift_short h.positive h.shorter ht (eq t m0)
  have near : Y =ᶠ[𝓝 t] S := by
    have d := (eligible h.positive h.shorter
      (show system m (S t) ∈ {0} ×ˢ layer (index a+1) by
        rw [eq _ m0]; exact ⟨rfl,layer_graph a ht⟩)).2
    obtain ⟨I,_,_,l,_⟩ := invert (an_system m (S t)) (eq t m0)
      (fun y e ↦ d.1 (e.trans (map_zero _).symm))
    have y : Tendsto Y (𝓝 t) (𝓝 (S t)) := y0 ▸ (ya _ ht).continuousAt
    filter_upwards [i.eventually_mem m0,y.eventually l,(an _ m0).continuousAt.eventually l]
      with u hu gy gs
    rw [ys _ hu.2] at gy
    rw [eq _ hu] at gs
    exact gy.symm.trans gs
  have r := (ya.mono inter_subset_right).eqOn_of_preconnected_of_eventuallyEq an
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected m0 near
  let Z (u : ℂ) := if u ∈ ball (0:ℂ) 1 then Y u else S u
  have localY (u) (hu : u ∈ ball (0:ℂ) 1) : Z u = Y u := ite_eq_left hu
  refine ⟨Z,fun u hu ↦ (ya u hu).congr ?_,?_,fun u hu ↦ by rw [localY u hu,ys _ hu]⟩
  · filter_upwards [isOpen_ball.eventually_mem hu] with x hx
    exact (localY _ hx).symm
  · filter_upwards [ball_mem_nhds 1 ps] with u hu
    by_cases a : u ∈ ball (0:ℂ) 1
    · exact (localY _ a).trans (r ⟨hu,a⟩)
    · exact ite_eq_right a

end NeutralCycle

end
end MandelbrotArea.Periods
