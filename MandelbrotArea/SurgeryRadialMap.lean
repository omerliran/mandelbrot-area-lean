module

public import MandelbrotArea.SurgeryRadialBound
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
# Normalizing a prescribed pair of points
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

@[expose] public def normalize (p : c ≠ a) (m : ℕ) := (radial m).trans (affine a c p)

public lemma at_zero (p : c ≠ a) (m : ℕ) : normalize p m 0 = a := by
  simp [normalize,radial_zero,affine_value]

public lemma at_one (p : c ≠ a) (m : ℕ) : normalize p m 1 = c := by
  simp [normalize,radial_one,affine_value]

public lemma distance (p : c ≠ a) (m : ℕ) (z : ℂ) :
    dist (normalize p m z) a = dist c a * ‖z‖^(2*m+1) := by
  rw [normalize,Homeomorph.trans_apply,affine_value,dist_eq_norm,add_sub_cancel_left,
    norm_mul,radial_apply,stretch_norm,dist_eq_norm]

public theorem normalize_smooth (p : c ≠ a) (m : ℕ) : Smooth (2*m+1) (normalize p m) := by
  have v : ContDiff ℝ 1 (⇑(affine a c p)) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨by positivity,(v.comp (stretch_smooth m)).contDiffOn,fun z _ ↦ ?_⟩
  have h : DifferentiableAt ℂ (affine a c p) (stretch m z) :=
    (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
  have e := Dilatation.compose (h.restrictScalars ℝ)
    ((stretch_smooth m).differentiable one_ne_zero z)
    (Dilatation.holomorphic h) (stretch_bound m z)
  rw [one_mul] at e
  exact e

public lemma normalize_limit (p : c ≠ a) (m : ℕ) : Limit (2*m+1) (normalize p m) :=
  ⟨fun _ ↦ normalize p m,fun _ ↦ normalize_smooth p m,fun _ _ ↦ tendsto_const_nhds⟩
end Copies
end
end MandelbrotArea.Periods.Surgery
