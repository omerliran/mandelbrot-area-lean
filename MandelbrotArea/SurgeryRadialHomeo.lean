module

public import MandelbrotArea.SurgeryRadialBase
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
# Properness and bijectivity give a global homeomorphism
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

public lemma stretch_smooth (m : ℕ) : ContDiff ℝ 1 (stretch m) :=
  (contDiff_id.pow (m+1)).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.pow m)

public lemma stretch_proper (m : ℕ) : IsProperMap (stretch m) := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨(stretch_smooth m).continuous,?_⟩
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  simp_rw [stretch_norm]
  exact (tendsto_pow_atTop (Nat.succ_ne_zero (2*m))).comp tendsto_norm_cobounded_atTop

@[expose] public def radial (m : ℕ) : ℂ ≃ₜ ℂ :=
  (Equiv.ofBijective (stretch m) ⟨stretch_injective m,stretch_surjective m⟩).toHomeomorphOfContinuousClosed
    (stretch_smooth m).continuous (stretch_proper m).isClosedMap

public lemma radial_apply (m : ℕ) (z : ℂ) : radial m z = stretch m z := rfl
public lemma radial_zero (m : ℕ) : radial m 0 = 0 := by simp [radial_apply,stretch]
public lemma radial_one (m : ℕ) : radial m 1 = 1 := by simp [radial_apply,stretch]
end Copies
end
end MandelbrotArea.Periods.Surgery
