module

public import MandelbrotArea.RadialSumProductGlue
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
# For almost every angle positive product projections select the true diagonal
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Product

open Susceptibility
open Lauricella (K)

@[expose] public def Positive (z : ℂ) := ∃ r : ℝ, 0 < r ∧ z = r

public lemma ratio (b : z ≠ 0) (h : Positive (w * conj z)) : Positive (w / z) := by
  obtain ⟨r,v,d⟩ := h
  have e : 0 < ‖z‖ := norm_pos_iff.mpr b
  refine ⟨r/‖z‖^2,by positivity,?_⟩
  rw [Complex.ofReal_div,← d,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  exact (mul_div_mul_right _ _ (show conj z ≠ 0 from (map_ne_zero _).mpr b)).symm

public lemma symmetric (h : Positive (w * conj z)) : Positive (z * conj w) := by
  obtain ⟨r,v,d⟩ := h
  exact ⟨r,v,by rw [← Complex.conj_ofReal r,← d,map_mul,Complex.conj_conj,mul_comm]⟩

@[expose] public def mirror (U : ↑components) : ↑components :=
  (Split.flip (period U) ⟨U,Collar.mem_block.mpr rfl⟩).val

public lemma same_period (U : ↑components) : period (mirror U) = period U :=
  Collar.mem_block.mp (Split.flip (period U) ⟨U,Collar.mem_block.mpr rfl⟩).property

public lemma reflection (U : ↑components) (l : ‖w‖ ≤ 1) :
    extended (mirror U) (conj w) = conj (extended U w) :=
  Moving.flip_chart (p:=period U) ⟨U,Collar.mem_block.mpr rfl⟩ l

@[expose] public def quotient (U V : ↑components) (w : ℂ) := extended U w / extended V w

public lemma analytic_quotient (U : ↑components) (h : 1 < period V) :
    AnalyticOnNhd ℂ (quotient U V) (closedBall 0 1) := by
  intro z l
  have t := mem_closedBall_zero_iff.mp l
  exact (at_circle U t).fun_div (at_circle V t) (LogMean.Common.boundary_ne h t)

public theorem distinct_right (d : U ≠ V) (h : 1 < period V) :
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      ¬ Positive (extended U z * conj (extended V z)) := by
  have a := analytic_quotient U h
  have b := analytic_quotient (mirror U) (V:=mirror V) (by rwa [same_period])
  rcases alternative a b with t|t
  · filter_upwards [self_mem_codiscreteWithin _] with z l
    have y := (mem_sphere_zero_iff_norm.mp l).le
    intro e
    obtain ⟨r,v,s⟩ := ratio (LogMean.Common.boundary_ne h y) e
    apply d
    refine (positive (U:=U) (V:=V) v (fun w i ↦ ?_)).1
    apply (div_eq_iff (LogMean.Common.boundary_ne h i.le)).mp
    exact (t w i.le).trans ((t _ y).symm.trans s)
  filter_upwards [self_mem_codiscreteWithin _,t] with z l j
  have y := mem_sphere_zero_iff_norm.mp l
  intro e
  obtain ⟨r,v,s⟩ := ratio (LogMean.Common.boundary_ne h y.le) e
  apply j
  rw [Complex.inv_eq_conj y,quotient,quotient,reflection U y.le,reflection V y.le,
    ← map_div₀,s,Complex.conj_ofReal]

public theorem distinct (d : U ≠ V) :
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      ¬ Positive (extended U z * conj (extended V z)) := by
  by_cases a : 1 < period V
  · exact distinct_right d a
  by_cases b : 1 < period U
  · exact (distinct_right d.symm b).mono fun _ h e ↦ h (symmetric e)
  have y := period_pos U
  have x := period_pos V
  exact (d ((Affine.only_first.mp (by omega : period U = 1)).trans
    (Affine.only_first.mp (by omega : period V = 1)).symm)).elim

public theorem finite (d : U ≠ V) :
    Set.Finite {w : ℂ | ‖w‖ = 1 ∧ Positive (extended U w * conj (extended V w))} := by
  have v := (isCompact_sphere (0:ℂ) 1).finite_sdiff_of_mem_codiscreteWithin
    (show {w | ¬Positive (extended U w * conj (extended V w))} ∈
      codiscreteWithin (Metric.sphere (0:ℂ) 1) from distinct d)
  exact v.subset fun _ h ↦ ⟨mem_sphere_zero_iff_norm.mpr h.1,fun y ↦ y h.2⟩

public theorem static (U : ↑components) (a : ℂ) :
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      ¬ Positive (extended U z * conj a) := by
  by_cases d : a = 0
  · subst a
    filter_upwards with z
    rintro ⟨r,v,e⟩
    rw [map_zero,mul_zero] at e
    exact (show (r:ℂ) ≠ 0 by exact_mod_cast v.ne') e.symm
  have u : AnalyticOnNhd ℂ (fun z ↦ extended U z / a) (closedBall 0 1) :=
    fun z l ↦ (at_circle U (mem_closedBall_zero_iff.mp l)).div_const
  have v : AnalyticOnNhd ℂ (fun z ↦ extended (mirror U) z / conj a) (closedBall 0 1) :=
    fun z l ↦ (at_circle _ (mem_closedBall_zero_iff.mp l)).div_const
  rcases alternative u v with t|t
  · have e : extended U 0 = extended U (1/2) := by
      have h := congrArg (· * a) ((t 0 (by simp)).trans (t (1/2) (by norm_num)).symm)
      simpa only [div_mul_cancel₀ _ d] using h
    have h := (Spectrum.univocal (by norm_num) (by norm_num) e).2
    norm_num at h
  filter_upwards [self_mem_codiscreteWithin _,t] with z l j
  have y := mem_sphere_zero_iff_norm.mp l
  intro e
  obtain ⟨r,v,s⟩ := ratio d e
  apply j
  rw [Complex.inv_eq_conj y,reflection U y.le,← map_div₀,s,Complex.conj_ofReal]

public theorem positive_diagonal (a : ‖z‖ = 1) (U : ↑components) :
    Positive (extended U z * conj (extended U z)) := by
  have t : extended U z ≠ 0 := by
    by_cases l : 1 < period U
    · exact LogMean.Common.boundary_ne l a.le
    have y := period_pos U
    rw [(cardioid (by omega : period U = 1) a).self_of_nhds]
    intro h
    have b : z = 0 ∨ z = 2 := by
      apply or_iff_not_imp_left.mpr
      intro d
      apply mul_left_cancel₀ d
      unfold Interior.parameter at h
      linear_combination -4*h
    rcases b with rfl|rfl <;> norm_num at a
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact ⟨_,sq_pos_of_pos (norm_pos_iff.mpr t),rfl⟩

end TracePair.Product

end
end MandelbrotArea.Periods.RadialSum
