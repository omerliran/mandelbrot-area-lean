module

public import MandelbrotArea.QuadraticArea
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import all Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The sharp disk bound for compact forward invariant sets

The function 4 − 4|z|² is positive precisely on the unit disk.
This proves the needed case of area rearrangement without a
normalization by the area of a possibly null set.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

open MeasureTheory
namespace QuadraticArea

private lemma unit_moment :
    (∫ z : ℂ in ball 0 1, 4*‖z‖^2) = 2*π := by
  rw [DiskArea.integral_ball_eq _ (by fun_prop) zero_le_one]
  simp only [norm_circleMap_zero, sq_abs, intervalIntegral.integral_const, smul_eq_mul]
  have e (s : ℝ) : s * ((π - -π) * (4*s^2)) = 8*π*s^3 := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

private lemma cut (t : IsCompact U) :
    4*volume.real U - (∫ z in U, 4*‖z‖^2) ≤ 2*π := by
  have u : volume.real (ball (0:ℂ) 1) = π := by
    simp [measureReal_def,Complex.volume_ball,NNReal.coe_real_pi]
  let B := ball (0:ℂ) 1
  let g := fun z : ℂ ↦ 4 - 4*‖z‖^2
  have b : MeasurableSet B := isOpen_ball.measurableSet
  have d : B ⊆ closedBall (0:ℂ) 1 := ball_subset_closedBall
  have m : U.indicator g ≤ B.indicator g := by
    intro z
    simp only [Set.indicator,g,B,mem_ball,dist_zero_right]
    split_ifs with hz r r
    · exact le_rfl
    · nlinarith [not_lt.mp r]
    · nlinarith [norm_nonneg z]
    · exact le_rfl
  have a : Continuous g := by unfold g; fun_prop
  have i := integral_mono (μ := volume) ((a.continuousOn.integrableOn_compact t).integrable_indicator t.measurableSet)
    (((a.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set d).integrable_indicator b) m
  rw [integral_indicator t.measurableSet,integral_indicator b] at i
  have e {K W : Set ℂ} (w : IsCompact W) (k : K ⊆ W) :
      (∫ z in K, g z) = 4*volume.real K - (∫ z in K, 4*‖z‖^2) := by
    have tc : IntegrableOn (fun _ : ℂ ↦ (4:ℝ)) K := (continuous_const.continuousOn.integrableOn_compact w).mono_set k
    have tf : IntegrableOn (fun z : ℂ ↦ 4*‖z‖^2) K :=
      ((show Continuous (fun z : ℂ ↦ 4*‖z‖^2) by fun_prop).continuousOn.integrableOn_compact w).mono_set k
    rw [show (∫ z in K, g z) = _ from integral_sub tc tf,setIntegral_const,smul_eq_mul,mul_comm]
  rw [e t Subset.rfl,e (isCompact_closedBall _ _) d] at i
  unfold B at i
  rw [unit_moment,u] at i
  linarith

public theorem bound (t : IsCompact U) (h : MapsTo (quad c) U U) : volume.real U ≤ π := by
  linarith [cut t,moment t h]

end QuadraticArea

end
end MandelbrotArea.Periods.ReturnJet
