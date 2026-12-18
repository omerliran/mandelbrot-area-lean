module

public import MandelbrotArea.DistortionPolar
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
# The Dirichlet energy of the physical cutoff
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

public lemma collar_compact (a : ℂ) (b d : ℝ) : IsCompact (collar a b d) := by
  apply (isCompact_closedBall a d).of_isClosed_subset
    (isClosed_Icc.preimage (continuous_const.dist continuous_id))
  exact fun z h ↦ mem_closedBall.mpr ((dist_comm z a).le.trans h.2)

public lemma weight_square (a : ℂ) (b d : ℝ) :
    (fun z ↦ weight a b d z ^ 2) =
      (collar a b d).indicator fun z ↦ (dist a z)⁻¹ ^ 2 := by
  ext z
  by_cases h : z ∈ collar a b d <;> simp [weight,h]

public lemma weight_integrable (a : ℂ) (hb : 0 < b) (d : ℝ) :
    Integrable (fun z ↦ weight a b d z ^ 2) := by
  rw [weight_square]
  apply IntegrableOn.integrable_indicator _ (collar_measurable ..)
  refine ContinuousOn.integrableOn_compact (collar_compact ..) ?_
  exact (((continuous_const.dist continuous_id).continuousOn).inv₀
    (fun _ h ↦ (hb.trans_le h.1).ne')).pow 2

public lemma norm_energy (hb : 0 < b) (bd : b ≤ d) :
    (∫ z in annulus (Icc b d), ‖z‖⁻¹ ^ 2) = 2 * π * Real.log (d/b) := by
  have s : Icc b d ⊆ Ioi 0 := fun _ h ↦ hb.trans_le h.1
  rw [polar_integral measurableSet_Icc s,Measure.volume_eq_prod]
  have e : ∀ x ∈ Icc b d ×ˢ Ioo (-π) π,
      polar (fun z ↦ ‖z‖⁻¹ ^ 2) x = x.1⁻¹ * (1:ℝ) := by
    intro x hx
    have xp : 0 < x.1 := s hx.1
    rw [polar,norm_circleMap_zero,abs_of_pos xp]
    field_simp
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioo) e,
    setIntegral_prod_mul (fun x : ℝ ↦ x⁻¹) (fun _ : ℝ ↦ (1:ℝ)),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le bd,
    integral_inv_of_pos hb (hb.trans_le bd),setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioo,max_eq_left (by linarith [Real.pi_pos] : 0 ≤ π - -π)]
  ring

public lemma weight_energy (a : ℂ) (hb : 0 < b) (bd : b ≤ d) :
    (∫ z, weight a b d z ^ 2) = 2 * π * Real.log (d/b) := by
  have e : (fun z ↦ weight a b d (a + z) ^ 2) =
      (annulus (Icc b d)).indicator fun z ↦ ‖z‖⁻¹ ^ 2 := by
    have tr : ∀ z : ℂ, dist a (a+z) = ‖z‖ := by
      intro z
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    have h : ∀ z : ℂ, a+z ∈ collar a b d ↔ z ∈ annulus (Icc b d) := by
      intro z
      change dist a (a+z) ∈ Icc b d ↔ ‖z‖ ∈ Icc b d
      rw [tr]
    ext z
    by_cases m : z ∈ annulus (Icc b d)
    · rw [weight,indicator_of_mem ((h z).mpr m),tr,indicator_of_mem m]
    · rw [weight,indicator_of_notMem (mt (h z).mp m),indicator_of_notMem m]; norm_num
  rw [← integral_add_left_eq_self (fun z ↦ weight a b d z ^ 2) a,e,
    integral_indicator (show MeasurableSet (annulus (Icc b d)) from measurable_norm measurableSet_Icc)]
  exact norm_energy hb bd

end
end MandelbrotArea.Periods.Distortion
