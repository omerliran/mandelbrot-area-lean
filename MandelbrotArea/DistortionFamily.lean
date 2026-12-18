module

public import MandelbrotArea.DistortionRatio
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
# Coverage from charts with logarithmically growing cost
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {ι : Type*} {centres : ι → ℂ} {regions : ι → Set ℂ}

/-- The cost after multiplication by the geometric coefficient is allowed
to grow at unit logarithmic rate. No common radius is required. -/
@[expose] public def Witness (c a : ℂ) (U : Set ℂ) (B : ℝ) : Prop :=
  ∃ (r : ℝ) (h : ℂ ≃ₜ ℂ) (κ : ℂ → ℝ), 0 < r ∧ r ≤ 1 ∧ Regular h r κ ∧ h 0 = a ∧
    (∃ x : ℂ, ‖x‖ ≤ 2 ∧ h x = c) ∧ MapsTo h (ball 0 r) U ∧
    rate r * (∫ z in band r, κ z) ≤ B

public theorem Witness.area (k : Witness c a U B) (fin : volume U ≠ ∞) :
    dist c a^2 * π ≤ Real.exp B * volume.real U := by
  obtain ⟨r,h,κ,hr,u,H,rfl,⟨x,hx,rfl⟩,m,e⟩ := k
  exact (H.area hr u hx m fin).trans
    (mul_le_mul_of_nonneg_right (Real.exp_monotone e) measureReal_nonneg)

/-- A count of distinct marked regions in terms of their own areas. -/
public theorem family_coverage (finite : ∀ i, volume (regions i) ≠ ∞)
    (v : ℕ → ι) (inj : Injective v)
    (charts : ∀ j, Witness c (centres (v j)) (regions (v j)) (B + Real.log ((j:ℝ)+1)))
    (n : ℕ) :
    ∃ s : Finset ι, s.card = n ∧
      ∀ i ∈ s, dist c (centres i)^2 * π ≤ Real.exp B * n * volume.real (regions i) := by
  classical
  refine ⟨(Finset.range n).image v,by rw [Finset.card_image_of_injective _ inj,
    Finset.card_range],?_⟩
  intro i m
  obtain ⟨j,t,rfl⟩ := Finset.mem_image.mp m
  have e := (charts j).area (finite _)
  rw [Real.exp_add,Real.exp_log (by positivity : 0 < (j:ℝ)+1)] at e
  have l : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp t
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le) measureReal_nonneg)

public theorem infinite_coverage (finite : ∀ i, volume (regions i) ≠ ∞)
    (charts : {i | Witness c (centres i) (regions i) B}.Infinite) (n : ℕ) :
    ∃ s : Finset ι, s.card = n ∧
      ∀ i ∈ s, dist c (centres i)^2 * π ≤ Real.exp B * n * volume.real (regions i) := by
  let e := charts.natEmbedding _
  refine family_coverage finite (fun j ↦ (e j).val) (Subtype.val_injective.comp e.injective)
    (fun j ↦ ?_) n
  obtain ⟨r,h,κ,hr,u,H,l,x,m,k⟩ := (e j).property
  exact ⟨r,h,κ,hr,u,H,l,x,m,k.trans (le_add_of_nonneg_right (Real.log_nonneg
    (le_add_of_nonneg_left (Nat.cast_nonneg _))))⟩

end
end MandelbrotArea.Periods.Distortion
