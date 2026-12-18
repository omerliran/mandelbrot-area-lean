module

public import MandelbrotArea.DistortionVariation
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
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
# Circle and radial oscillation of the pullback
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

public lemma path_bound (a : ℂ) (hb : 0 < b) (bd : b ≤ d) (pq : p ≤ q)
    (ac : AbsolutelyContinuousOnInterval (h ∘ γ) p q)
    (diff : ∀ᵐ t ∂volume.restrict (Ioo p q), DifferentiableAt ℝ h (γ t))
    (der : ∀ t, ∃ z, HasDerivAt γ z t ∧ ‖z‖ = s) :
    ∀ᵐ t ∂volume.restrict (Ioo p q),
      |deriv (potential a b d ∘ (h ∘ γ)) t| ≤ s * density h a b d (γ t) := by
  have cp := (cap_lipschitz a b d).comp_absolutelyContinuousOnInterval ac
  filter_upwards [diff,ae_restrict_of_ae cp.ae_differentiableAt,
    ae_restrict_mem measurableSet_Ioo] with t ft ct mt
  obtain ⟨z,dz,nz⟩ := der t
  have cc := ct (by rw [uIcc_of_le pq];exact Ioo_subset_Icc_self mt)
  have fg := ft.hasFDerivAt.comp_hasDerivAt t dz
  apply (deriv_potential_le hb bd fg cc).trans
  calc
    _ ≤ weight a b d (h (γ t)) * (speed h (γ t)*‖z‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ h (γ t)).le_opNorm z) (weight_nonneg ..)
    _ = _ := by rw [nz,density]; ring

public lemma circle_closed (s : ℝ) : circleMap 0 s (-π) = circleMap 0 s π := by
  have e := periodic_circleMap 0 s (-π)
  rw [show -π + 2*π = π by ring] at e
  exact e.symm

public lemma arg_circle (hz : ‖z‖ = s) :
    ∃ u ∈ Icc (-π) π, circleMap 0 s u = z := by
  refine ⟨z.arg,Ioc_subset_Icc_self (Complex.arg_mem_Ioc z),?_⟩
  rw [circleMap_zero,← hz,Complex.norm_mul_exp_arg_mul_I]

public lemma circle_speed (hs : 0 ≤ s) (t : ℝ) :
    ∃ z, HasDerivAt (circleMap 0 s) z t ∧ ‖z‖ = s :=
  ⟨_,hasDerivAt_circleMap 0 s t,by rw [norm_mul,Complex.norm_I,mul_one,
    norm_circleMap_zero,abs_of_nonneg hs]⟩

public lemma ray_speed (v t : ℝ) :
    ∃ z, HasDerivAt (fun s ↦ circleMap 0 s v) z t ∧ ‖z‖ = 1 := by
  have h : HasDerivAt (fun y : ℝ ↦ (y:ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  simp only [circleMap_zero]
  exact ⟨_,h.mul_const _,by rw [one_mul,Complex.norm_exp_ofReal_mul_I]⟩

@[expose] public def value (h : ℂ ≃ₜ ℂ) (a : ℂ) (b d s t : ℝ) :=
  potential a b d (h (circleMap 0 s t))

@[expose] public def around (f : ℂ → ℝ) (s : ℝ) :=
  ∫ t in Ioo (-π) π, polar f (s,t)

@[expose] public def along (f : ℂ → ℝ) (r t : ℝ) :=
  ∫ s in Ioo (r/2) 4, polar f (s,t)

public lemma loop_bound (a : ℂ) (hb : 0 < b) (bd : b ≤ d) (hs : 0 ≤ s)
    (ac : AbsolutelyContinuousOnInterval (fun t ↦ h (circleMap 0 s t)) (-π) π)
    (diff : ∀ᵐ t ∂volume.restrict (Ioo (-π) π), DifferentiableAt ℝ h (circleMap 0 s t))
    (i : IntegrableOn (fun t ↦ polar (density h a b d) (s,t)) (Ioo (-π) π))
    (hu : u ∈ Icc (-π) π) (hv : v ∈ Icc (-π) π) :
    2 * |value h a b d s v - value h a b d s u| ≤ around (density h a b d) s := by
  have k := path_bound (γ := circleMap 0 s) (h := h) a hb bd
    (neg_le_self Real.pi_pos.le) ac diff (circle_speed hs)
  have e : AbsolutelyContinuousOnInterval (value h a b d s) (-π) π :=
    potential_ac a hb bd ac
  exact (variation e i k hu hv).2 (by rw [value,value,circle_closed])

public lemma line_bound (a : ℂ) (hb : 0 < b) (bd : b ≤ d) (hr : 0 < r)
    (ac : AbsolutelyContinuousOnInterval (fun s ↦ h (circleMap 0 s v)) (r/2) 4)
    (diff : ∀ᵐ s ∂volume.restrict (Ioo (r/2) 4), DifferentiableAt ℝ h (circleMap 0 s v))
    (i : IntegrableOn (fun s ↦ polar (density h a b d) (s,v)) (Ioo (r/2) 4))
    (hs : s ∈ Icc (r/2) 4) (ht : t ∈ Icc (r/2) 4) :
    r * |value h a b d t v - value h a b d s v| ≤ 2 * along (density h a b d) r v := by
  have k := path_bound (γ := fun s ↦ circleMap 0 s v) (h := h)
    a hb bd (hs.1.trans hs.2) ac diff (ray_speed v)
  have e : AbsolutelyContinuousOnInterval (fun y ↦ value h a b d y v) (r/2) 4 :=
    potential_ac a hb bd ac
  have g : IntegrableOn (fun s ↦ 2/r * polar (density h a b d) (s,v)) (Ioo (r/2) 4) :=
    i.const_mul _
  have kk : ∀ᵐ y ∂volume.restrict (Ioo (r/2) 4),
      |deriv (fun z ↦ value h a b d z v) y| ≤ 2/r * polar (density h a b d) (y,v) := by
    filter_upwards [k,ae_restrict_mem measurableSet_Ioo] with y ky my
    refine ky.trans ?_
    change 1 * density h a b d _ ≤ 2/r * (y * density h a b d _)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (density_nonneg ..)
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith [my.1]
  have u := (variation e g kk hs ht).1
  rw [integral_const_mul] at u
  exact (mul_le_mul_of_nonneg_left u hr.le).trans_eq (by unfold along; field_simp)

end
end MandelbrotArea.Periods.Distortion
