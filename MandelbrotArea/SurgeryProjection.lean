module

public import MandelbrotArea.SurgeryWindowArea
public import MandelbrotArea.TargetChart
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Schwarz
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
# Actual projections from the terminal disk to each cut coordinate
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

@[expose] public def project (j : ℕ) (z : ℂ) :=
  invFunOn (p.cuts.data j).target Renorm.disk (p.target (z/4))

public lemma normalized (m : x ∈ ball (0:ℂ) 4) : x/4 ∈ Renorm.disk := by
  rw [Renorm.disk,mem_ball_zero_iff,norm_div,show ‖(4:ℂ)‖ = 4 by norm_num,
    div_lt_one (by norm_num)]
  exact mem_ball_zero_iff.mp m

public lemma landing (t : j ∈ p.cuts.indices) (m : x ∈ ball (0:ℂ) 4) :
    p.target (x/4) ∈ (p.cuts.data j).after :=
  p.history.inside j t (mem_image_of_mem _ (normalized m))

public lemma nested (t : j ∈ p.cuts.indices) (m : x ∈ ball (0:ℂ) 4) :
    p.target (x/4) ∈ (p.cuts.data j).target '' Renorm.disk := by
  have e := p.landing t m
  rw [Step.after,image_comp] at e
  exact image_mono (p.history.entries _ t).trim.into.image_subset e

public lemma in_disk (t : j ∈ p.cuts.indices) (m : x ∈ ball (0:ℂ) 4) :
    p.project j x ∈ Renorm.disk :=
  (invFunOn_pos (p.nested t m)).1

public lemma target_project (t : j ∈ p.cuts.indices) (m : x ∈ ball (0:ℂ) 4) :
    (p.cuts.data j).target (p.project j x) = p.target (x/4) :=
  (invFunOn_pos (p.nested t m)).2

public lemma avoids (t : j ∈ p.cuts.indices) (m : x ∈ ball (0:ℂ) 4) :
    (p.cuts.data j).margin/8 ≤ dist (p.project j x) (p.cuts.data j).mark := by
  obtain ⟨z,b,q⟩ := p.landing t m
  have d := p.history.entries j t
  have e := d.visit.chart.target.inj (p.in_disk t m) (d.trim.into b)
    ((p.target_project t m).trans q.symm)
  rw [e]
  exact d.trim.avoids _ b

public lemma projection (t : j ∈ p.cuts.indices) : Projection (p.project j) := by
  have u := (p.history.entries j t).visit.chart
  have d := DiskMap.of_bij u.target.ana u.target.inj.bijOn_image
  refine ⟨fun z m ↦ ?_,?_,fun _ m ↦ p.in_disk t m⟩
  · have a : AnalyticAt ℂ (fun x : ℂ ↦ x/4) z := analyticAt_id.div_const
    exact (d.inverse _ (p.nested t m)).comp (f:=fun x ↦ p.target (x/4))
      ((p.visit.chart.target.ana _ (normalized m)).comp (f:=fun x : ℂ ↦ x/4) a)
  · have m : (0:ℂ) ∈ ball (0:ℂ) 4 := mem_ball_self (by norm_num)
    apply u.target.inj (p.in_disk t m) Charts.center_mem
    rw [p.target_project t m,zero_div,p.visit.chart.base,u.base]

public lemma injective (t : j ∈ p.cuts.indices) : InjOn (p.project j) (ball 0 4) := by
  intro z m w n e
  have q : p.target (z/4) = p.target (w/4) := by
    rw [← p.target_project t m,e,p.target_project t n]
  exact (div_left_inj' (by norm_num : (4:ℂ) ≠ 0)).mp
    (p.visit.chart.target.inj (normalized m) (normalized n) q)

/-- The projected point, followed by the original univalent inverse at
the cut time, lands on the terminal target at the specified coordinate. -/
public lemma solve (t : j ∈ p.cuts.indices) (m : x ∈ ball (0:ℂ) 4) :
    (quad c)^[j] ((p.cuts.data j).source (p.project j x)) = p.target (x/4) :=
  ((p.history.entries j t).visit.chart.solves _ (p.in_disk t m)).trans
    (p.target_project t m)

end Run

end
end MandelbrotArea.Periods.Surgery
