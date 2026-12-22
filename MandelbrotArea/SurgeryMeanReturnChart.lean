module

public import MandelbrotArea.SurgeryMeanReturnMaximum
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
# Simultaneous control at every multiple inside a central disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public lemma half_image (H : ↑components) :
    ball (central H).val (1/(8*jac H)) ⊆
      (inverseBranch (central H)).g '' ball 0 (1/2) := by
  have m : jac H * ‖deriv (inverseBranch (central H)).g 0‖ = 1 := by
    have a := congrArg norm (inverseBranch (central H)).derivative
    rw [norm_mul,norm_one] at a
    rw [show jac H = ‖centerDerivative (central H).val (Periods.index (central H))‖ from by
      rw [Periods.index,central_spec]; rfl]
    exact a
  have h : ball (0:ℂ) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have k := koebe_quarter' ((inverseBranch (central H)).analytic.mono h)
    ((inverseBranch (central H)).injective.mono h)
  have j := jac_pos H
  rw [(inverseBranch (central H)).center,
    show 1/2*‖deriv (inverseBranch (central H)).g 0‖/4 = 1/(8*jac H) by
      field_simp; linarith] at k
  exact k

public theorem all_multiples (H : ↑components)
    (u : z ∈ ball (central H).val (1/(8*jac H))) (k : ℕ) :
    ‖dyn z (period H*k)‖ ≤ 64 := by
  obtain ⟨w,v,rfl⟩ := half_image H u
  have m := mem_ball_zero_iff.mp v
  have s := Circuit.inside (central H)
    (mem_ball_zero_iff.mpr (show ‖w‖ < 1 by linarith)) (period H*k)
  have e : Periods.index (central H) + 1 = period H := by
    rw [Periods.index,central_spec,Nat.sub_add_cancel (period_pos H)]
  rw [e,Nat.mul_mod_right,show dyn ((inverseBranch (central H)).g w) 0 = 1 from rfl,
    norm_one,mul_one] at s
  have y : 1/4 ≤ (1-‖w‖)^2 := by nlinarith
  have l := mul_le_mul_of_nonneg_right y
    (norm_nonneg (dyn ((inverseBranch (central H)).g w) (period H*k)))
  linarith
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
