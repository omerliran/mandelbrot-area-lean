module

public import MandelbrotArea.QuadCutSize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Removing the singular part of a double pole on a compact patch
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
namespace Cutoff

/-- We retain the simple pole at a. The double pole is removed using
the coordinate F, which need not be defined by an orbit. -/
public theorem remove_inner (k : IsCompact U) (m : a ∈ U) (j : InjOn F U)
    (d : AnalyticOnNhd ℂ F U) (o : deriv F a ≠ 0) :
    IntegrableOn (fun z ↦ 1/(z-a)^2 - (deriv F z/(F z-F a))^2) U := by
  let G := fun z ↦ 1 - (deriv F z / dslope F a z)^2
  have w : G a = 0 := by simp [G,dslope_same,div_self o]
  have p : ContinuousOn (dslope G a) U := by
    intro z e
    have s : dslope F a z ≠ 0 := by
      by_cases h : z = a
      · rwa [h,dslope_same]
      rw [dslope_of_ne F h,slope_def_field]
      exact div_ne_zero (sub_ne_zero.mpr (fun q ↦ h (j e m q))) (sub_ne_zero.mpr h)
    have v : AnalyticAt ℂ G z :=
      analyticAt_const.sub (((d _ e).deriv.div (d _ e).dslope s).fun_pow 2)
    exact v.dslope.continuousAt.continuousWithinAt
  obtain ⟨R,t⟩ := k.isBounded.subset_ball a
  refine (((Pushforward.inv_integrable a a R).mono_set t).mul_continuousOn p k).congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae (μ:=volume) (s:=U) (Pushforward.ae_different a),
    ae_restrict_mem (μ:=volume) k.measurableSet] with z h e
  have y := sub_ne_zero.mpr (show F z ≠ F a from fun q ↦ h (j e m q))
  have x := sub_ne_zero.mpr h
  rw [dslope_of_ne G h,slope_def_field,w,sub_zero]
  unfold G
  rw [dslope_of_ne F h,slope_def_field]
  field_simp

public theorem remove (k : IsCompact U) (m : U ∈ 𝓝 a) (j : InjOn F U)
    (d : AnalyticOnNhd ℂ F U) (o : deriv F a ≠ 0) (v : ℂ) (t : ℝ) :
    IntegrableOn (fun z ↦ pole a v z -
      U.indicator (fun z ↦ (deriv F z/(F z-F a))^2) z) (ball 0 t) := by
  let P := fun z ↦ 1/(z-a)^2 - U.indicator (fun z ↦ (deriv F z/(F z-F a))^2) z
  have u : IntegrableOn P U := by
    apply (remove_inner k (mem_of_mem_nhds m) j d o).congr_fun _ k.measurableSet
    intro z e
    simp only [P,indicator_of_mem e]
  obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp m
  have y : IntegrableOn P (ball (0:ℂ) t \ U) := by
    have a₀ : ContinuousOn (fun z : ℂ ↦ 1/(z-a)^2) (closedBall 0 t \ ball a r) := by
      refine continuousOn_const.div (by fun_prop) ?_
      intro z e
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun l ↦ e.2 (l ▸ mem_ball_self p)))
    apply ((a₀.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
      (sdiff_subset_sdiff ball_subset_closedBall s)).congr_fun _
      (measurableSet_ball.diff k.measurableSet)
    intro z e
    simp only [P,indicator_of_notMem e.2,sub_zero]
  have a₁ := (y.union u).mono_set (show ball (0:ℂ) t ⊆ ball (0:ℂ) t \ U ∪ U from
    fun _ e ↦ or_iff_not_imp_right.mpr (fun q ↦ ⟨e,q⟩))
  refine (a₁.add (Pushforward.atom a v 0 t)).congr_fun ?_ measurableSet_ball
  intro z _
  simp only [P,pole,Pi.add_apply]
  ring

public theorem Tube.pole_integrable_to (h : Tube c q r R B) (en : n ≤ q) (l : i ≤ n) (v : ℂ) (t : ℝ) :
    IntegrableOn (fun z ↦ pole (critical i c) v z - principal c n i r z) (ball 0 t) := by
  have u := remove (compact c i r) (h.mark (l.trans en)) (h.suffix_to en l)
    ((iterate_entire c _).mono (subset_univ _)) (h.tail_regular_to en l) v t
  rwa [forward l] at u

public theorem Tube.pole_integrable (h : Tube c n r R B) (l : i ≤ n) (v : ℂ) (t : ℝ) :
    IntegrableOn (fun z ↦ pole (critical i c) v z - principal c n i r z) (ball 0 t) :=
  h.pole_integrable_to le_rfl l v t

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
