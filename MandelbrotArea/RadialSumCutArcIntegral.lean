module

public import MandelbrotArea.RadialSumCutArcPhase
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Exact weighted angular integrals on both sides of the crossing
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace ArcArea

open Real (sin cos arccos arctan)
variable {t l θ : ℝ}

public lemma inner (d : 0 < y) (h : y < x) (l : ℝ) (e : θ ∈ Ioo 0 (opening x y r)) :
    sample l x y r θ = flux l x y θ := by
  have a : scale x y θ ≤ r^2 := by
    by_contra! u
    have b : cos θ ≤ (x^2+y^2-r^2)/(2*x*y) :=
      (le_div_iff₀ (by have := d.trans h;positivity)).mpr (by rw [scale] at u;linarith)
    have v := Real.arccos_le_arccos b
    rw [Real.arccos_cos e.1.le (e.2.le.trans (Real.arccos_le_pi _))] at v
    exact e.2.not_ge v
  rw [sample,min_eq_right a,mul_div_cancel₀ _ (scale_pos d h θ).ne']

public lemma outer (d : 0 < y) (h : y < x) (l : ℝ) (e : θ ∈ Ioo (opening x y r) π) :
    sample l x y r θ = r^2*(flux l x y θ / scale x y θ) := by
  have a : r^2 ≤ scale x y θ := by
    by_contra! u
    have b : (x^2+y^2-r^2)/(2*x*y) ≤ cos θ :=
      (div_le_iff₀ (by have := d.trans h;positivity)).mpr (by rw [scale] at u;linarith)
    have v := Real.arccos_le_arccos b
    rw [Real.arccos_cos ((Real.arccos_nonneg _).trans e.1.le) e.2.le] at v
    exact e.1.not_ge v
  rw [sample,min_eq_left a]

public lemma continuous_sample (d : 0 < y) (h : y < x) (l r : ℝ) :
    Continuous (sample l x y r) := by
  have u : Continuous (scale x y) := by unfold scale; fun_prop
  have b : Continuous (flux l x y) := by unfold flux;fun_prop
  exact (continuous_const.min u).mul (b.div u fun θ ↦ (scale_pos d h θ).ne')

public theorem integral (d : 0 < y) (h : y < x) (l r : ℝ) :
    (∫ θ in (0:ℝ)..π, sample l x y r θ) = formula l x y r := by
  have u := (continuous_sample d h l r).intervalIntegrable (μ:=volume)
  let v := opening x y r
  have b : (∫ θ in (0:ℝ)..v, sample l x y r θ) =
      content l x y v - content l x y 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Real.arccos_nonneg _)
      (by unfold content;fun_prop) (fun θ e ↦ ?_) (u _ _)
    rw [inner d h _ e]
    exact content_deriv _ _ _ _
  have a : (∫ θ in v..π, sample l x y r θ) =
      r^2*phase l x y π-r^2*phase l x y v := by
    have c : Continuous (phase l x y) :=
      continuous_iff_continuousAt.mpr fun θ ↦ (phase_deriv d h l θ).continuousAt
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun θ ↦ r^2*phase l x y θ)
      (Real.arccos_le_pi _) (by fun_prop) (fun θ e ↦ ?_) (u _ _)
    rw [outer d h _ e]
    exact (phase_deriv d h _ _).const_mul _
  rw [←intervalIntegral.integral_add_adjacent_intervals (u 0 v) (u v π),b,a]
  have z : phase l x y π = l*π := by simp [phase]
  have w : content l x y 0 = 0 := by simp [content]
  rw [z,w,formula]
  dsimp [v]
  ring

public theorem integral_full (d : 0 < y) (h : y < x) (l r : ℝ) :
    (∫ θ in (0:ℝ)..(2*π), sample l x y r θ) = 2 * formula l x y r := by
  have u := (continuous_sample d h l r).intervalIntegrable (μ:=volume)
  have b := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π)
    (sample l x y r) (2*π)
  have v : (fun θ ↦ sample l x y r (2*π-θ)) = sample l x y r := by
    funext θ
    simp only [sample,flux,scale,Real.cos_two_pi_sub]
  rw [v,sub_zero,show 2*π-π=π by ring] at b
  rw [←intervalIntegral.integral_add_adjacent_intervals (u 0 π) (u π (2*π)),←b,
    integral d h,two_mul]

end ArcArea

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
