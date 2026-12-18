module

public import MandelbrotArea.DistortionCap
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
# Polar coordinates on arbitrary measurable sets of radii
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {J : Set ℝ}

@[expose] public def annulus (J : Set ℝ) : Set ℂ := {z | ‖z‖ ∈ J}

@[expose] public def polar (f : ℂ → ℝ) (x : ℝ × ℝ) :=
  x.1 * f (circleMap 0 x.1 x.2)

public lemma polar_repr (x : ℝ × ℝ) :
    Complex.polarCoord.symm x = circleMap 0 x.1 x.2 := by
  simp [circleMap_zero,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

public lemma polar_measurable (m : Measurable f) : Measurable (polar f) := by
  unfold polar
  refine measurable_fst.mul (m.comp (show Measurable (fun x : ℝ × ℝ ↦ circleMap 0 x.1 x.2) from ?_))
  simp only [circleMap_zero]
  fun_prop

public lemma polar_box (s : J ⊆ Ioi (0:ℝ)) :
    Ioi (0:ℝ) ×ˢ Ioo (-π) π ∩ J ×ˢ univ = J ×ˢ Ioo (-π) π := by
  ext x
  exact ⟨fun e ↦ ⟨e.2.1,e.1.2⟩,fun e ↦ ⟨⟨s e.1,e.2⟩,e.1,mem_univ _⟩⟩

public lemma polar_integral (m : MeasurableSet J) (s : J ⊆ Ioi 0) (f : ℂ → ℝ) :
    (∫ z in annulus J, f z) =
    ∫ x in J ×ˢ Ioo (-π) π, polar f x := by
  have a : MeasurableSet (annulus J) := measurable_norm m
  rw [← integral_indicator a,← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have e : ∀ x ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      x.1 • (annulus J).indicator f (Complex.polarCoord.symm x) =
        (J ×ˢ univ).indicator (polar f) x := by
    intro x hx
    have pp : ‖Complex.polarCoord.symm x‖ = x.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos (show 0 < x.1 from hx.1)]
    have l : Complex.polarCoord.symm x ∈ annulus J ↔ x.1 ∈ J := by
      change ‖Complex.polarCoord.symm x‖ ∈ J ↔ _
      rw [pp]
    by_cases e : x.1 ∈ J
    · rw [indicator_of_mem (l.mpr e),indicator_of_mem (show x ∈ J ×ˢ (univ : Set ℝ) from
        ⟨e,mem_univ _⟩),polar_repr,smul_eq_mul]
      rfl
    · rw [indicator_of_notMem (mt l.mp e),indicator_of_notMem
        (show x ∉ J ×ˢ (univ : Set ℝ) from fun h ↦ e h.1),smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e,
    setIntegral_indicator (m.prod MeasurableSet.univ),polar_box s]

public lemma polar_lintegral (m : MeasurableSet J) (s : J ⊆ Ioi 0) (f : ℂ → ℝ) :
    (∫⁻ z in annulus J, ENNReal.ofReal (f z)) =
    ∫⁻ x in J ×ˢ Ioo (-π) π, ENNReal.ofReal (polar f x) := by
  have a : MeasurableSet (annulus J) := measurable_norm m
  let g := fun z ↦ ENNReal.ofReal (f z)
  rw [← lintegral_indicator a,← Complex.lintegral_comp_polarCoord_symm,polarCoord_target]
  have e : ∀ x ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal x.1 • (annulus J).indicator g (Complex.polarCoord.symm x) =
        (J ×ˢ univ).indicator (fun x ↦ ENNReal.ofReal (polar f x)) x := by
    intro x hx
    have xp : 0 < x.1 := hx.1
    have pp : ‖Complex.polarCoord.symm x‖ = x.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos (show 0 < x.1 from hx.1)]
    have l : Complex.polarCoord.symm x ∈ annulus J ↔ x.1 ∈ J := by
      change ‖Complex.polarCoord.symm x‖ ∈ J ↔ _
      rw [pp]
    by_cases e : x.1 ∈ J
    · rw [indicator_of_mem (l.mpr e),indicator_of_mem (show x ∈ J ×ˢ (univ : Set ℝ) from
        ⟨e,mem_univ _⟩),polar_repr,smul_eq_mul,polar,ENNReal.ofReal_mul xp.le]
    · rw [indicator_of_notMem (mt l.mp e),indicator_of_notMem
        (show x ∉ J ×ˢ (univ : Set ℝ) from fun h ↦ e h.1),smul_zero]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e,
    setLIntegral_indicator (m.prod MeasurableSet.univ),inter_comm,polar_box s]

public lemma polar_integrable (m : MeasurableSet J) (s : J ⊆ Ioi 0)
    (mf : Measurable f) (nn : ∀ z, 0 ≤ f z) :
    IntegrableOn (polar f) (J ×ˢ Ioo (-π) π) ↔ IntegrableOn f (annulus J) := by
  have rr : 0 ≤ᵐ[volume.restrict (J ×ˢ Ioo (-π) π)] polar f := by
    filter_upwards [ae_restrict_mem (m.prod measurableSet_Ioo)] with x hx
    exact mul_nonneg (le_of_lt (s hx.1)) (nn _)
  have zz : 0 ≤ᵐ[volume.restrict (annulus J)] f := Eventually.of_forall nn
  have l := (hasFiniteIntegral_iff_ofReal rr)
  have e := (hasFiniteIntegral_iff_ofReal zz)
  rw [polar_lintegral m s] at e
  exact ⟨fun h ↦ ⟨mf.aestronglyMeasurable,e.mpr (l.mp h.2)⟩,
    fun h ↦ ⟨(polar_measurable mf).aestronglyMeasurable,l.mpr (e.mp h.2)⟩⟩

public lemma polar_ae {P : ℂ → Prop} (m : MeasurableSet J) (s : J ⊆ Ioi 0)
    (mp : MeasurableSet {z | P z}) (e : ∀ᵐ z ∂volume.restrict (annulus J), P z) :
    ∀ᵐ x ∂volume.restrict (J ×ˢ Ioo (-π) π), P (circleMap 0 x.1 x.2) := by
  let f : ℂ → ℝ := ({z | P z}ᶜ).indicator (fun _ ↦ (1:ℝ))
  have mf : Measurable f := measurable_const.indicator mp.compl
  have n : (∫⁻ z in annulus J, ENNReal.ofReal (f z)) = 0 := by
    rw [lintegral_eq_zero_iff' mf.ennreal_ofReal.aemeasurable]
    filter_upwards [e] with z hz
    simp [f,hz]
  rw [polar_lintegral m s,lintegral_eq_zero_iff'
    (polar_measurable mf).ennreal_ofReal.aemeasurable] at n
  filter_upwards [n,ae_restrict_mem (m.prod measurableSet_Ioo)] with x hx hm
  by_contra h
  have xp : 0 < x.1 := s hm.1
  simp [f,polar,h,xp.not_ge] at hx

end
end MandelbrotArea.Periods.Distortion
