module

public import MandelbrotArea.AreaDisks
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
# Integrated distortion on a fixed annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

/-- The open band on which the cost of a chart is charged. -/
@[expose] public def band (r : ℝ) : Set ℂ := {z | ‖z‖ ∈ Ioo (r/2) 4}

public lemma band_measurable (r : ℝ) : MeasurableSet (band r) :=
  measurable_norm measurableSet_Ioo

/-- The real operator norm, even for maps which reverse orientation. -/
@[expose] public def speed (h : ℂ ≃ₜ ℂ) (z : ℂ) : ℝ := ‖fderiv ℝ h z‖

/-- Absolute Jacobian of the plane map. -/
@[expose] public def jac (h : ℂ ≃ₜ ℂ) (z : ℂ) : ℝ := |(fderiv ℝ h z).det|

/-- Polar absolute continuity and the a.e. finite distortion inequality. No
change-of-variables hypothesis is imposed on null sets of the source. -/
public structure Regular (h : ℂ ≃ₜ ℂ) (r : ℝ) (κ : ℂ → ℝ) : Prop where
  circles : ∀ᵐ s ∂volume.restrict (Ioo (r/2) 4),
    AbsolutelyContinuousOnInterval (fun t ↦ h (circleMap 0 s t)) (-π) π
  rays : ∀ᵐ t ∂volume.restrict (Ioo (-π) π),
    AbsolutelyContinuousOnInterval (fun s ↦ h (circleMap 0 s t)) (r/2) 4
  diff : ∀ᵐ z ∂volume.restrict (band r), DifferentiableAt ℝ h z
  cost : IntegrableOn κ (band r)
  nonneg : ∀ᵐ z ∂volume.restrict (band r), 0 ≤ κ z
  distortion : ∀ᵐ z ∂volume.restrict (band r), speed h z ^ 2 ≤ κ z * jac h z

/-- A component marked by its actual centre and a specified parameter. -/
@[expose] public def Chart (c : ℂ) (V : ↑components) (r M : ℝ) : Prop :=
  ∃ (h : ℂ ≃ₜ ℂ) (κ : ℂ → ℝ), Regular h r κ ∧ h 0 = (central V).val ∧
    (∃ x : ℂ, ‖x‖ ≤ 2 ∧ h x = c) ∧ MapsTo h (ball 0 r) V.val ∧
    (∫ z in band r, κ z) ≤ M

end
end MandelbrotArea.Periods.Distortion
