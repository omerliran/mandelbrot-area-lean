module

public import MandelbrotArea.SurgeryCopiesDilatation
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
# Two smaller source disks inside the domain of the smooth maps
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

/-- No nondegeneracy assumption on the derivative is needed. -/
public structure Smooth (K : ℝ) (h : ℂ ≃ₜ ℂ) : Prop where
  nonneg : 0 ≤ K
  regular : ContDiffOn ℝ 1 (h : ℂ → ℂ) (ball 0 4)
  bound : ∀ z ∈ ball 0 4, Dilatation (fderiv ℝ h z) K

@[expose] public def localMap (a : ℂ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (2/3:ℂ) (by norm_num)).trans (Homeomorph.addLeft a)

public lemma local_apply (a z : ℂ) : localMap a z = a+(2/3:ℂ)*z := rfl

public lemma local_lt (p : ‖a‖ ≤ 5/4) (v : z ∈ closedBall (0:ℂ) 4) :
    localMap a z ∈ ball 0 4 := by
  rw [local_apply,mem_ball_zero_iff]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul]
  norm_num
  linarith only [mem_closedBall_zero_iff.mp v,p]

public lemma local_diff (a z : ℂ) : DifferentiableAt ℂ (localMap a) z :=
  (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)

public lemma Smooth.local_dilation (s : Smooth K h) (p : ‖a‖ ≤ 5/4)
    (v : z ∈ closedBall (0:ℂ) 4) :
    Dilatation (fderiv ℝ ((localMap a).trans h) z) K := by
  have u := local_lt p v
  have e := (s.regular.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds u)
  have b := local_diff a z
  have w := Dilatation.compose e (b.restrictScalars ℝ) (s.bound _ u) (Dilatation.holomorphic b)
  rw [mul_one] at w
  exact w
end Copies
end
end MandelbrotArea.Periods.Surgery
