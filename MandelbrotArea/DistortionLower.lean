module

public import MandelbrotArea.DistortionFubini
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
# An explicit lower length estimate from the two crossing families
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {V : ℝ → ℝ → ℝ}

public lemma around_nonneg (nn : ∀ z, 0 ≤ W z) (hs : 0 ≤ s) : 0 ≤ around W s :=
  integral_nonneg fun _ ↦ mul_nonneg hs (nn _)

public lemma Slices.arcs (H : Slices r V W) (hr : 0 < r) (hr' : r ≤ 1)
    (nn : ∀ z, 0 ≤ W z)
    (hit₀ : ∀ s ∈ Ioo (r/2) r, ∃ u ∈ Icc (-π) π, V s u = A)
    (hit₁ : ∀ t ∈ Ioo 2 4, ∃ u ∈ Icc (-π) π, V t u = B) :
    ∃ s ∈ Ioo (r/2) r, ∃ t ∈ Ioo (2:ℝ) 4, ∀ v ∈ Icc (-π) π,
      r * (|V s v - A| + |V t v - B|) ≤ ∫ z in band r, W z := by
  have x : Ioo (r/2) r ⊆ Ioo (r/2) 4 := Ioo_subset_Ioo le_rfl (by linarith)
  have y : Ioo (2:ℝ) 4 ⊆ Ioo (r/2) 4 := Ioo_subset_Ioo (by linarith) le_rfl
  obtain ⟨s,hs,qs,as⟩ := good_slice (half_lt_self hr) (H.circles.mono_set x)
    (ae_restrict_of_ae_restrict_of_subset x H.loops)
  obtain ⟨t,ht,qt,at'⟩ := good_slice (show (2:ℝ) < 4 by norm_num) (H.circles.mono_set y)
    (ae_restrict_of_ae_restrict_of_subset y H.loops)
  obtain ⟨u,hu,eu⟩ := hit₀ s hs
  obtain ⟨w,hw,ew⟩ := hit₁ t ht
  have d : Disjoint (Ioo (r/2) r) (Ioo 2 4) :=
    Set.disjoint_left.mpr (fun _ hx hy ↦ by linarith [hx.2,hy.1])
  have n : 0 ≤ᵐ[volume.restrict (Ioo (r/2) 4)] around W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact around_nonneg nn ((half_pos hr).trans hz.1).le
  have h := setIntegral_mono_set H.circles n (Eventually.of_forall
    (show Ioo (r/2) r ∪ Ioo 2 4 ⊆ Ioo (r/2) 4 from union_subset x y))
  rw [setIntegral_union d measurableSet_Ioo (H.circles.mono_set x) (H.circles.mono_set y),
    H.first] at h
  refine ⟨s,hs,t,ht,?_⟩
  intro v hv
  have f := qs _ hu _ hv
  have g := qt _ hw _ hv
  rw [eu] at f
  rw [ew] at g
  rw [mul_add]
  refine (add_le_add ?_ ?_).trans h
  · linarith only [mul_le_mul_of_nonneg_left f hr.le,as]
  · linarith only [mul_le_mul_of_nonneg_right (show r ≤ 4 by linarith)
      (abs_nonneg (V t v - B)),g,at']

public theorem Slices.lower (H : Slices r V W) (hr : 0 < r) (hr' : r ≤ 1)
    (nn : ∀ z, 0 ≤ W z)
    (hit₀ : ∀ s ∈ Ioo (r/2) r, ∃ u ∈ Icc (-π) π, V s u = A)
    (hit₁ : ∀ t ∈ Ioo 2 4, ∃ u ∈ Icc (-π) π, V t u = B) :
    r * (B-A) ≤ (1 + 1/π) * ∫ z in band r, W z := by
  obtain ⟨s,hs,t,ht,l⟩ := H.arcs hr hr' nn hit₀ hit₁
  obtain ⟨v,hv,line,e⟩ := good_slice (by linarith [Real.pi_pos] : -π < π) H.rays H.lines
  have a := l v (Ioo_subset_Icc_self hv)
  have k := line s ⟨hs.1.le,by linarith [hs.2]⟩ t ⟨by linarith [ht.1],ht.2.le⟩
  rw [H.second] at e
  have b : r * |V t v - V s v| ≤ (1/π) * ∫ z in band r, W z := by
    rw [one_div,le_inv_mul_iff₀ Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left k Real.pi_pos.le,e]
  have c : B-A ≤ |V s v-A| + |V t v-B| + |V t v-V s v| := by
    linarith only [le_abs_self (V s v-A),neg_le_abs (V t v-B),le_abs_self (V t v-V s v)]
  exact (mul_le_mul_of_nonneg_left c hr.le).trans (by
    rw [mul_add,add_mul,one_mul]
    exact add_le_add a b)

end
end MandelbrotArea.Periods.Distortion
