module

public import MandelbrotArea.SurgeryRadialDerivative
public import MandelbrotArea.SurgeryRadialHomeo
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
# The distortion of the stretch grows linearly in the exponent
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

public lemma stretch_norms (m : ℕ) (z : ℂ) :
    ‖dz (fderiv ℝ (stretch m) z)‖ = (m+1:ℝ)*‖z‖^(2*m) ∧
    ‖db (fderiv ℝ (stretch m) z)‖ = (m:ℝ)*‖z‖^(2*m) := by
  rw [(stretch_parts m z).1,(stretch_parts m z).2]
  simp only [norm_mul,norm_pow,Complex.norm_conj,Complex.norm_natCast]
  constructor
  · rw [show ‖(m+1:ℂ)‖=(m+1:ℝ) by simpa using Complex.norm_natCast (m+1),
      mul_assoc,← pow_add,two_mul]
  cases m with
  | zero => simp
  | succ m => rw [mul_assoc,← pow_add,show m+1+1+(m+1-1)=2*(m+1) by omega]

public lemma stretch_bound (m : ℕ) (z : ℂ) :
    Dilatation (fderiv ℝ (stretch m) z) (2*m+1) := by
  have p : (m:ℝ) < m+1 := by linarith
  have q : 0 < (m:ℝ)+1 := by positivity
  have e : ratio (m/(m+1)) = 2*(m:ℝ)+1 := by
    rw [ratio,div_eq_iff (sub_ne_zero.mpr
      (ne_of_gt ((div_lt_one q).mpr p)))]
    field_simp
    ring
  rw [← e]
  apply dilatation ((div_lt_one q).mpr p)
  rw [(stretch_norms m z).1,(stretch_norms m z).2,← mul_assoc,div_mul_cancel₀ _ q.ne']
end Copies
end
end MandelbrotArea.Periods.Surgery
