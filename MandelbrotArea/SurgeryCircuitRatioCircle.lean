module

public import MandelbrotArea.SurgeryCircuitRatioJensen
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
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Circular inequality at a zero of arbitrary multiplicity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitRatio
open Real (circleAverage)
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- The leading coefficient controls the logarithmic size even at high multiplicity. -/
public theorem circle (p : 0 < t) (j : 0 < A)
    (h : Continuous U) (aG : ∀ z, AnalyticAt ℂ g z) (e : ‖g c‖ = A^k)
    (b : ∀ z ∈ sphere c t, ‖(z-c)^k * g z‖ ≤ Real.exp (U z)) :
    (k:ℝ) * Real.log (t*A) ≤ circleAverage U c t := by
  let F := fun z ↦ (t:ℂ)^k * g z
  have aF : ∀ z, AnalyticAt ℂ F z := fun z ↦ analyticAt_const.mul (aG z)
  have w : ‖F c‖ = (t*A)^k := by
    unfold F
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos p,e,mul_pow]
  have s : 0 < ‖F c‖ := by rw [w]; positivity
  have d := Real.log_le_log s (Distortion.mean_lower p aF (norm_pos_iff.mp s))
  rw [w,Real.log_pow,Distortion.mean,Real.log_exp] at d
  have f : AnalyticOnNhd ℂ F (sphere c |t|) := fun z _ ↦ aF z
  have l := f.meromorphicOn.circleIntegrable_log_norm
  let m := fun z ↦ if F z = 0 then U z else Real.log ‖F z‖
  have y : (fun z ↦ Real.log ‖F z‖) =ᶠ[codiscreteWithin (sphere c |t|)] m := by
    filter_upwards [Distortion.away (a:=c) (R:=t) aF ⟨c,norm_pos_iff.mp s⟩] with z u
    exact (ite_eq_right u).symm
  rw [Real.circleAverage_congr_codiscreteWithin y p.ne'] at d
  refine le_trans d (Real.circleAverage_mono (CircleIntegrable.congr_codiscreteWithin y l)
    h.continuousOn.circleIntegrable' ?_)
  intro z hz
  rw [abs_of_pos p] at hz
  unfold m
  split
  · exact le_rfl
  next u =>
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr u)).mpr
    have a := b z hz
    rw [norm_mul,norm_pow,mem_sphere_iff_norm.mp hz] at a
    unfold F
    rwa [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
