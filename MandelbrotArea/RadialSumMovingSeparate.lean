module

public import MandelbrotArea.RadialSumMovingProject
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Projected roots remain distinct except at finitely many multipliers on the circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Moving

open Susceptibility
open Lauricella (K)

open scoped Classical
open Split (Pair)

public lemma separate (f g : ℂ → ℂ) (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (b : AnalyticOnNhd ℂ g (closedBall 0 1)) (d : f 0 ≠ g 0) :
    ∀ᶠ w in codiscreteWithin (Metric.sphere (0:ℂ) 1), f w ≠ g (conj w) := by
  have c : AnalyticOnNhd ℂ (fun z ↦ g z⁻¹) (Metric.sphere (0:ℂ) 1) := by
    intro z h
    have u := mem_sphere_zero_iff_norm.mp h
    have e : z ≠ 0 := by rintro rfl; simp at u
    have j : z⁻¹ ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff,norm_inv,u,inv_one]
    exact (b z⁻¹ j).comp (analyticAt_inv e)
  have v := (a.mono sphere_subset_closedBall).eqOn_or_eventually_ne_of_preconnected
    c (isPreconnected_sphere (by simp) _ _)
  rcases v with v|v
  · have A : Real.circleAverage f 0 1 = f 0 := by
      apply DiffContOnCl.circleAverage
      rw [abs_one]; exact a.differentiableOn.diffContOnCl_ball (Subset.rfl)
    have B : Real.circleAverage g 0 1 = g 0 := by
      apply DiffContOnCl.circleAverage
      rw [abs_one]; exact b.differentiableOn.diffContOnCl_ball (Subset.rfl)
    apply False.elim
    apply d
    rw [← A,← B,← Real.circleAverage_zero_one_congr_inv (f:=g)]
    exact Real.circleAverage_congr_sphere (by rwa [abs_one])
  filter_upwards [v,self_mem_codiscreteWithin _] with w h k
  rwa [← Complex.inv_eq_conj (mem_sphere_zero_iff_norm.mp k)]

public lemma fixed (u : Node p) : extended u.val 0 = Arithmetic.coordinate u :=
  LogMean.Post.central_value u.val

public lemma collision {u v : Pair p} (l : u ≠ v) :
    ∀ᶠ w in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      mark Split.weight w (conj w) u ≠ mark Split.weight w (conj w) v := by
  let F := fun z ↦ Split.weight * (extended u.1.val z - extended v.1.val z)
  let G := fun z ↦ (1-Split.weight) * (extended v.2.val z - extended u.2.val z)
  have e (u : Node p) : AnalyticOnNhd ℂ (extended u.val) (closedBall 0 1) :=
    fun w h ↦ at_circle u.val (mem_closedBall_zero_iff.mp h)
  have a : AnalyticOnNhd ℂ F (closedBall 0 1) := fun w h ↦
    analyticAt_const.mul ((e u.1 w h).sub (e v.1 w h))
  have b : AnalyticOnNhd ℂ G (closedBall 0 1) := fun w h ↦
    analyticAt_const.mul ((e v.2 w h).sub (e u.2 w h))
  have d : F 0 ≠ G 0 := by
    intro h
    simp only [F,G,fixed] at h
    apply l
    apply Split.injective p
    unfold Split.point Split.project
    linear_combination h
  filter_upwards [separate F G a b d] with w r
  intro h; apply r
  unfold F G
  unfold mark at h
  linear_combination h

public theorem generic (p : ℕ) :
    ∀ᶠ w in codiscreteWithin (Metric.sphere (0:ℂ) 1), regular p w := by
  simp only [regular,Injective]
  apply eventually_all.mpr
  intro u
  apply eventually_all.mpr
  intro v
  by_cases l : u = v
  · exact Eventually.of_forall fun _ _ ↦ l
  exact (collision l).mono fun _ h e ↦ (h e).elim

public theorem finite_exceptions (p : ℕ) :
    Set.Finite {w : ℂ | ‖w‖ = 1 ∧ ¬ regular p w} := by
  have v := (isCompact_sphere (0:ℂ) 1).finite_sdiff_of_mem_codiscreteWithin
    (show {w | regular p w} ∈ codiscreteWithin (Metric.sphere (0:ℂ) 1) from generic p)
  exact v.subset fun w h ↦ ⟨mem_sphere_zero_iff_norm.mpr h.1,h.2⟩

end TracePair.Moving

end
end MandelbrotArea.Periods.RadialSum
