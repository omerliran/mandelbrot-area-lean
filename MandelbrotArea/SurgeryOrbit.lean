module

public import MandelbrotArea.SurgeryProjection
import Mathlib.Analysis.Analytic.Uniqueness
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
# The inclusion maps follow one backward orbit of the quadratic
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Run

variable (p : Run c R τ L)

@[expose] public def orbit (j : ℕ) (z : ℂ) :=
  (quad c)^[p.i-j] (p.source (z/4))

public lemma orbit_analytic (j : ℕ) : AnalyticOnNhd ℂ (p.orbit j) (ball 0 4) := by
  intro z m
  exact ((Renorm.Envelope.entire c (p.i-j)).analyticAt _).comp
    (f:=fun x ↦ p.source (x/4))
    ((p.visit.chart.source.ana _ (normalized m)).comp (f:=fun x : ℂ ↦ x/4)
      analyticAt_id.div_const)

public lemma orbit_solve (t : j ≤ p.i) (m : x ∈ ball (0:ℂ) 4) :
    (quad c)^[j] (p.orbit j x) = p.target (x/4) := by
  rw [orbit,← iterate_add_apply,Nat.add_sub_of_le t,p.visit.chart.solves _ (normalized m)]

public lemma orbit_center (t : j ≤ p.i) : (quad c)^[j] (p.orbit j 0) = 0 := by
  rw [p.orbit_solve t (mem_ball_self (by norm_num)),zero_div,p.visit.chart.base]

public lemma orbit_mark (j : ℕ) : p.orbit j (4*p.mark) = (quad c)^[p.i-j] c := by
  rw [orbit,mul_div_cancel_left₀ _ (by norm_num : (4:ℂ) ≠ 0),p.visit.here]

public lemma marked_point : ∃ x ∈ ball (0:ℂ) 4,
    ∀ j ≤ p.i, p.orbit j x ∈ trace c p.start p.n j := by
  have h : (quad c)^[p.n-p.i] c ∈ p.source '' Renorm.disk :=
    p.through (mem_image_of_mem _ p.first.wide.2.1)
  obtain ⟨z,u,e⟩ := h
  refine ⟨4*z,?_,fun j l ↦ ?_⟩
  · rw [mem_ball_zero_iff,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
    exact mul_lt_of_lt_one_right (by norm_num) (mem_ball_zero_iff.mp u)
  rw [orbit,mul_div_cancel_left₀ _ (by norm_num : (4:ℂ) ≠ 0),e,← iterate_add_apply,
    show p.i-j+(p.n-p.i)=p.n-j by have := p.le; omega]
  exact mem_image_of_mem _ p.first.wide.2.1

public lemma identify (t : j ∈ p.cuts.indices) (m : x ∈ ball (0:ℂ) 4)
    (d : p.orbit j x ∈ (p.cuts.data j).source '' Renorm.disk) :
    (p.cuts.data j).source (p.project j x) = p.orbit j x := by
  have h := (p.history.entries j t).visit.chart
  obtain ⟨z,u,rfl'⟩ := d
  have a := p.orbit_solve (p.history.earlier j t).le m
  rw [← rfl',h.solves _ u] at a
  exact (congrArg (p.cuts.data j).source
    (h.target.inj (p.in_disk t m) u ((p.target_project t m).trans a.symm))).trans rfl'

/-- The target projections correspond to the forward images of the very
same inverse sheet through the terminal mark. -/
public theorem orbit_project (t : j ∈ p.cuts.indices) :
    EqOn ((p.cuts.data j).source ∘ p.project j) (p.orbit j) (ball 0 4) := by
  have b := p.history.entries j t
  obtain ⟨z,y,e⟩ := p.marked_point
  have v := b.through (e j (p.history.earlier j t).le)
  have d : AnalyticOnNhd ℂ ((p.cuts.data j).source ∘ p.project j) (ball 0 4) :=
    fun _ m ↦ (b.visit.chart.source.ana _ (p.in_disk t m)).comp
      ((p.projection t).analytic _ m)
  apply d.eqOn_of_preconnected_of_eventuallyEq (p.orbit_analytic j)
    (convex_ball _ _).isPreconnected y
  filter_upwards [((p.orbit_analytic j) _ y).continuousAt.eventually
    (b.visit.chart.source_open.mem_nhds v),isOpen_ball.mem_nhds y] with x w m
  exact p.identify t m w

end Run

end
end MandelbrotArea.Periods.Surgery
