module

public import MandelbrotArea.SurgeryCircuitJetLog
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
# Local detection of a root by logarithmic coefficients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitJet
open Real (circleAverage)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- Pull a function on the plane back to the measurement disk. -/
@[expose] public def pull (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (z : ℂ) :=
  f (c+R*z)

public lemma first (d : DifferentiableAt ℂ f c) (p : 0 < R) :
    ‖logarithmic (pull f c R) 0‖ = R * ‖deriv f c‖ / ‖f c‖ := by
  have h : HasDerivAt (fun z : ℂ ↦ c+R*z) (R:ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_add c
  have l := d.hasDerivAt
  have e : HasDerivAt (pull f c R) (deriv f c * (R:ℂ)) 0 := by
    have q : HasDerivAt f (deriv f c) (c+R*0) := by simpa using l
    exact q.comp (0:ℂ) h
  have u : pull f c R 0 = f c := by simp [pull]
  simp [logarithmic,coeff,e.deriv,u,Real.norm_of_nonneg p.le,mul_comm]

/-- A finite jet test for a root. Higher orders can be used when the
first derivative is small. -/
public theorem witness (d : Differentiable ℂ f) (s : Continuous U) (p : 0 < R)
    (b : ∀ z ∈ ball c R, ‖f z‖^2 ≤ ‖f c‖^2 * Real.exp (U z) ∧ 0 ≤ U z)
    (l : ((m:ℝ)+1)*((m:ℝ)+3)*(∫ z in ball c R, U z) <
      R^2*π*‖logarithmic (pull f c R) m‖) :
    ∃ a ∈ ball c R, f a = 0 := by
  by_contra! h
  have a : AnalyticOnNhd ℂ (pull f c R) (ball 0 1) := by
    intro z _
    exact (d.analyticAt _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have q (z : ℂ) (u : z ∈ ball (0:ℂ) 1) : c+R*z ∈ ball c R := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp u)
  apply l.not_ge
  apply omission a (fun z u ↦ h _ (q z u)) s p
  intro z u
  simpa only [pull,mul_zero,add_zero] using b _ (q z u)
end CircuitJet

end
end MandelbrotArea.Periods.Surgery
