module

public import MandelbrotArea.SurgeryYoungUniform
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
/-!
# Quadratic fields with complex coefficients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

@[expose] public def poly (x y z w : ℂ) := x*w^2+y*w+z

public lemma poly_size (e : ‖x‖+‖y‖ ≤ L) (d : ‖z‖ ≤ η*L)
    (v : ‖w‖ ≤ 1) : ‖poly x y z w‖ ≤ L*(‖w‖+η) := by
  have u := norm_add_le (x*w^2) (y*w)
  rw [norm_mul,norm_mul,norm_pow] at u
  have a : ‖w‖^2 ≤ ‖w‖ := pow_le_of_le_one (norm_nonneg _) v (by decide)
  unfold poly
  linarith only [norm_add_le (x*w^2+y*w) z,u,d,mul_le_mul_of_nonneg_right e (norm_nonneg w),
    mul_le_mul_of_nonneg_left a (norm_nonneg x)]

public lemma poly_lip (e : 2*‖x‖+‖y‖ ≤ L) (z : ℂ)
    (p : ‖w‖ ≤ 1) (q : ‖v‖ ≤ 1) :
    ‖poly x y z w-poly x y z v‖ ≤ L*‖w-v‖ := by
  have a : poly x y z w-poly x y z v = (x*(w+v)+y)*(w-v) := by unfold poly;ring
  rw [a,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  linarith only [e,mul_le_mul_of_nonneg_left
    (show ‖w+v‖ ≤ 2 by linarith only [norm_add_le w v,p,q]) (norm_nonneg x)]

@[expose] public def driver (X Y Z : ℕ → ℂ) (i : ℕ) :=
  poly (X i) (Y i) (Z i)

public lemma step (X Y Z : ℕ → ℂ) (i j : ℕ) (w : ℂ) :
    inc (driver X Y Z) i j w = poly (X j-X i) (Y j-Y i) (Z j-Z i) w := by
  unfold inc driver poly
  ring
end Young

end
end MandelbrotArea.Periods.Surgery
