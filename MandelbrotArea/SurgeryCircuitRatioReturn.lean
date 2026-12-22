module

public import MandelbrotArea.SurgeryCircuitRatioPrice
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
# Orbit values suffice for the integral bound on the center derivative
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
/-- Three orbit values at times n+1, q+1 and n+q+2 measured from 0.
Only two distinct values occur when q=n. -/
@[expose] public def cost (c : ℂ) (n q : ℕ) (z : ℂ) : ℝ :=
  Real.log (max 1
    (max (‖critical n z‖^2) ‖critical (n+1+q) z^2-critical q z^2‖ / ‖critical n c‖^2))

public lemma cost_cont (c : ℂ) (n q : ℕ) : Continuous (cost c n q) := by
  have s (i : ℕ) : Continuous (critical i) := (critical_entire _).continuous
  unfold cost
  apply Continuous.log _ (fun _ ↦ by positivity)
  fun_prop

public theorem orbit_price (H : ↑components) (v : period H ∣ n+1)
    (w : q+1 = period H*k) (s : critical n c ≠ 0)
    (p : 0 < ρ) (b : dist c (central H).val + ρ ≤ R) :
    ρ^2*π*(k:ℝ)*(Real.log (ρ*jac H)-1/2) ≤ ∫ z in ball c R, cost c n q z := by
  let F := fun z ↦ critical n z ^ 2 / critical n c ^ 2
  obtain ⟨g,ag,h,e⟩ := leading H v k
  rw [← w] at h
  have aF : ∀ z, AnalyticAt ℂ F z := by
    intro z
    exact (((critical_entire n).analyticAt z).pow 2).div_const
  refine price p (jac_pos H) b ag e h aF (div_self (pow_ne_zero _ s)) (cost_cont c n q) ?_
  intro z _
  have t : F z * bridge (n+1) (q+1) z =
      (critical (n+1+q) z^2-critical q z^2) / critical n c^2 := by
    unfold F
    rw [squares,div_mul_eq_mul_div]
  rw [t]
  unfold cost F
  rw [Real.exp_log (by positivity),norm_div,norm_div,norm_pow,norm_pow]
  exact ⟨(div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg _)).trans
      (le_max_right ..),(div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg _)).trans
      (le_max_right ..)⟩
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
