module

public import MandelbrotArea.SurgeryCircuitRatioCycles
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
# Exact vanishing order even for a repeated center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitRatio
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- At a center the order is the number of complete circuits, and the
leading coefficient has modulus precisely the corresponding power of the
multiplier derivative. -/
public theorem leading (H : ↑components) (v : period H ∣ r) (k : ℕ) :
    ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, bridge r (period H*k) x = (x-(central H).val)^k * g x) ∧
      ‖g (central H)‖ = jac H ^ k := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ 1,fun _ ↦ analyticAt_const,fun _ ↦ by simp [bridge],by simp⟩
  | succ k ih =>
    let i := period H-1
    let j := period H*k+i
    let a := (central H).val
    let f := fun x ↦ critical (r+j) x + critical j x
    obtain ⟨g,u,e,d⟩ := extend H v k i ih
    have b : ∀ x, AnalyticAt ℂ f x :=
      fun x ↦ ((critical_entire _).analyticAt x).add ((critical_entire _).analyticAt x)
    have o : f a = 0 := (matching H v k i).1.trans
      (by rw [show critical i (central H) = 0 from (central_hit H).hit,mul_zero])
    have l : period H*(k+1) = j+1 := by
      rw [Nat.mul_succ]
      exact congrArg (period H*k+·) (Nat.sub_add_cancel (period_pos H)).symm |>.trans
        (Nat.add_assoc _ i 1).symm
    refine ⟨fun x ↦ dslope f a x * g x,fun x ↦ (b x).dslope.mul (u x),?_,?_⟩
    · intro x
      have h := sub_smul_dslope f a x
      rw [smul_eq_mul,o,sub_zero] at h
      rw [l,bridge]
      change f x * bridge r j x = (x-a)^(k+1) * (dslope f a x * g x)
      rw [show bridge r j x = _ from e x,← h]
      unfold a
      ring
    change ‖dslope f a a * g a‖ = _
    rw [dslope_same,show deriv f a = _ from (matching H v k i).2,norm_mul,norm_mul,
      show ‖g a‖ = _ from d,pow_succ]
    have y : jac H = ‖(2:ℂ)‖ * ‖dyn a i‖ * ‖deriv (critical i) a‖ := by
      rw [jac,centerDerivative,norm_mul,norm_mul]
    rw [y]
    unfold a
    ring
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
