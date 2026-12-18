module

public import MandelbrotArea.RadialSumForwardLeading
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

/-!
# Separating the small fixed point from the forward transfer trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open LogMean Gap

variable (M : Motion n)

@[expose] public def eigen (z c : ℂ) := mulAt c (M.move z c) n
@[expose] public def positive (p : ℕ) (c : ℂ) :=
  ∑ z ∈ phases n, eigen M z c ^ p
@[expose] public def small (p : ℕ) (c : ℂ) := (2 * Post.mark M c)^(n*p)

public lemma eigen_zero (e : z ∈ phases n) : eigen M z 0 = (2:ℂ)^n := by
  rw [eigen,M.initial z e,(phase_point M.pos e).2]

public lemma eigen_analytic (e : z ∈ phases n) : AnalyticAt ℂ (eigen M z) 0 := by
  have b : M.reciprocal z 0 ≠ 0 := by
    rw [Motion.reciprocal,M.initial z e,(phase_point M.pos e).2]
    exact inv_ne_zero (pow_ne_zero _ (by norm_num))
  simpa only [Motion.reciprocal,inv_inv,eigen] using! (M.reciprocal_analytic _ e).fun_inv b

public lemma positive_analytic (p : ℕ) : AnalyticAt ℂ (positive M p) 0 :=
  Finset.analyticAt_fun_sum _ fun _ e ↦ (eigen_analytic M e).fun_pow p

public lemma small_analytic (p : ℕ) : AnalyticAt ℂ (small M p) 0 :=
  (analyticAt_const.fun_mul (analyticAt_id.fun_mul (Post.ratio_analytic M))).fun_pow _

public theorem split (p : ℕ) : ∀ᶠ c in 𝓝[≠] (0:ℂ),
    (∑ z ∈ fixed c n, mulAt c z n ^ p) = positive M p c + small M p c := by
  filter_upwards [M.identifies,M.eventually_injective.filter_mono nhdsWithin_le_nhds,
    (Post.marks M).filter_mono nhdsWithin_le_nhds] with c y l e
  obtain ⟨a,b,d,g⟩ := e
  have w : ∑ z ∈ (phases n).erase 1, eigen M z c ^ p =
      ∑ z ∈ fixed c n \ fixed c 1, mulAt c z n ^ p := by
    rw [←y,Finset.sum_image (l.mono (Finset.erase_subset _ _))]
    rfl
  rw [Finset.sum_erase_eq_sub (one_phase n M.pos),
    Finset.sum_sdiff_eq_sub (fixed_inclusion one_pos (one_dvd _) M.pos)] at w
  have u : Post.mark M c ∈ fixed c 1 := (fixed_iff one_pos).mpr a
  have r : mulAt c (Post.mark M c) n = (2*Post.mark M c)^n :=
    inv_injective ((Post.fixed_weight u n).trans (inv_pow _ _))
  rw [Post.fixed_pair a d,Finset.sum_insert (by simpa using d),Finset.sum_singleton,b,r,
    ← pow_mul] at w
  rw [positive,small]
  unfold eigen at *
  linear_combination -w

public theorem recurrence (u : p+1 < 2^n) :
    (fun c ↦ positive M (p+1) c + small M (p+1) c + diagonal p n c)
      =ᶠ[𝓝 0] diagonal (p+1) n := by
  have y := ((positive_analytic M (p+1)).fun_add
    (small_analytic M (p+1))).fun_add (diagonal_analytic p n)
  apply (y.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (diagonal_analytic _ _).continuousAt).mp
  filter_upwards [split M (p+1),eventually_allowed M.pos] with c i l
  rw [←i,moment_eq M.pos (l _ (dvd_refl _)) u,sub_add_cancel]

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
