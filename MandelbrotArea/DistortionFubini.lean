module

public import MandelbrotArea.DistortionPaths
import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Selecting polar slices outside the exceptional null sets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

public lemma good_slice {P : ℝ → Prop} (pq : p < q)
    (i : IntegrableOn φ (Ioo p q)) (e : ∀ᵐ t ∂volume.restrict (Ioo p q), P t) :
    ∃ t ∈ Ioo p q, P t ∧ (q-p)*φ t ≤ ∫ s in Ioo p q, φ s := by
  have z : volume.restrict (Ioo p q) ≠ 0 := by
    rw [Ne,Measure.restrict_eq_zero,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr pq)).ne'
  have k := (ae_restrict_mem measurableSet_Ioo).and e
  obtain ⟨x,hx,l⟩ := exists_notMem_null_le_average z i (ae_iff.mp k)
  have m : x ∈ Ioo p q ∧ P x := not_not.mp hx
  rw [setAverage_eq,smul_eq_mul,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr pq.le),
    le_inv_mul_iff₀ (sub_pos.mpr pq)] at l
  exact ⟨x,m.1,m.2,l⟩

public structure Slices (r : ℝ) (V : ℝ → ℝ → ℝ) (W : ℂ → ℝ) : Prop where
  loops : ∀ᵐ s ∂volume.restrict (Ioo (r/2) 4), ∀ u ∈ Icc (-π) π, ∀ v ∈ Icc (-π) π,
    2 * |V s v - V s u| ≤ around W s
  lines : ∀ᵐ v ∂volume.restrict (Ioo (-π) π), ∀ s ∈ Icc (r/2) 4, ∀ t ∈ Icc (r/2) 4,
    r * |V t v - V s v| ≤ 2 * along W r v
  circles : IntegrableOn (around W) (Ioo (r/2) 4)
  rays : IntegrableOn (along W r) (Ioo (-π) π)
  first : (∫ s in Ioo (r/2) 4, around W s) = ∫ z in band r, W z
  second : (∫ t in Ioo (-π) π, along W r t) = ∫ z in band r, W z

public theorem Regular.slices (H : Regular h r κ) (hr : 0 < r)
    (a : ℂ) (hb : 0 < b) (bd : b ≤ d) :
    Slices r (value h a b d) (density h a b d) := by
  let W := density h a b d
  have sub : Ioo (r/2) 4 ⊆ Ioi 0 := fun _ e ↦ (half_pos hr).trans e.1
  have i := (polar_integrable measurableSet_Ioo sub (density_measurable h a b d)
    (density_nonneg h a b d)).mpr (H.upper a hb bd).1
  have e := polar_ae measurableSet_Ioo sub (measurableSet_of_differentiableAt ℝ h) H.diff
  have j : (∫ z in band r, W z) =
      ∫ x in Ioo (r/2) 4 ×ˢ Ioo (-π) π, polar W x :=
    polar_integral measurableSet_Ioo sub W
  unfold IntegrableOn at i
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at i e j
  refine ⟨?_,?_,i.integral_prod_left,i.integral_prod_right,?_,?_⟩
  · filter_upwards [H.circles,Measure.ae_ae_of_ae_prod e,i.prod_right_ae,
      ae_restrict_mem measurableSet_Ioo] with s ac df it hs
    exact fun _ u _ v ↦ loop_bound a hb bd (le_of_lt (show 0 < s from sub hs)) ac df it u v
  · have u := Measure.measurePreserving_swap.quasiMeasurePreserving.ae e
    filter_upwards [H.rays,Measure.ae_ae_of_ae_prod u,i.prod_left_ae] with t ac df it
    exact fun _ x _ y ↦ line_bound a hb bd hr ac df it x y
  · exact (integral_prod _ i).symm.trans j.symm
  · exact (integral_prod_symm _ i).symm.trans j.symm

end
end MandelbrotArea.Periods.Distortion
