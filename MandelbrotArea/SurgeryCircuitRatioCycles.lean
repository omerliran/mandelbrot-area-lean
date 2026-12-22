module

public import MandelbrotArea.SurgeryCircuitRatioBase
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
# Matching values and derivatives at every complete return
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
public lemma matching (H : ↑components) (v : period H ∣ r) (k i : ℕ) :
    let j := period H*k+i
    critical (r+j) (central H) + critical j (central H) = 2*critical i (central H) ∧
    deriv (fun c ↦ critical (r+j) c+critical j c) (central H) = 2*deriv (critical i) (central H) := by
  obtain ⟨l,rfl⟩ := v
  dsimp only
  rw [deriv_fun_add ((critical_entire _).differentiableAt)
    ((critical_entire _).differentiableAt),
    (centered_repeat H l _).1,(centered_repeat H l _).2,
    (centered_repeat H k _).1,(centered_repeat H k _).2,two_mul,two_mul]
  exact ⟨rfl,rfl⟩

/-- Extend an exact factorization through an incomplete circuit. -/
public lemma extend (H : ↑components) (v : period H ∣ r) (k i : ℕ)
    (h : ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, bridge r (period H*k) x = (x-(central H).val)^k * g x) ∧
      ‖g (central H)‖ = jac H ^ k) :
    ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, bridge r (period H*k+i) x = (x-(central H).val)^k * g x) ∧
      ‖g (central H)‖ = jac H ^ k * ‖dyn (central H) i‖ := by
  induction i with
  | zero => simpa only [Nat.add_zero,show dyn (central H) 0 = 1 from rfl,norm_one,mul_one] using h
  | succ i ih =>
    obtain ⟨g,u,e,a⟩ := ih
    refine ⟨fun x ↦ (critical (r+(period H*k+i)) x + critical (period H*k+i) x)*g x,fun x ↦
      (((critical_entire _).analyticAt _).add ((critical_entire _).analyticAt _)).mul (u x),?_,?_⟩
    · intro x
      rw [← Nat.add_assoc,bridge]
      dsimp only
      rw [e]
      ring
    dsimp only
    have ξ := (matching H v k i).1
    rw [ξ,dyn_succ,norm_mul,norm_mul _ (dyn _ _),a]
    ring
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
