module

public import MandelbrotArea.TraceWeakTruncate
public import MandelbrotArea.CloseReturns
public import MandelbrotArea.JuliaPotential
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The escape rate with an absolute error at infinity
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

@[expose] public def green (c z : ℂ) := -Real.log (Julia.value c z)

public lemma continuous_value : Continuous (uncurry Julia.value) :=
  (Continuous.potential (superF 2)).comp
    (continuous_fst.prodMk (RiemannSphere.continuous_coe.comp continuous_snd))

public lemma continuous_green : Continuous (uncurry green) :=
  (continuous_value.log fun x ↦ (Julia.value_pos x.1 x.2).ne').neg

public theorem iterate_green (c z : ℂ) (n : ℕ) :
    green c ((quad c)^[n] z) = 2^n * green c z := by
  unfold green
  rw [show (quad c)^[n] z = point c z n from rfl,Julia.value_iter,Real.log_pow]
  push_cast
  ring

public lemma diagonal (c : ℂ) (n : ℕ) :
    green c (critical n c) = 2^n * green c c := by
  rw [critical_eq,iterate_green]

public lemma asymptotic (p : 4 ≤ ‖y‖) (q : ‖c‖ ≤ ‖y‖) :
    |‖y‖ * Julia.value c y - 1| ≤ 0.8095 * ‖y‖ ^ (-(0.864:ℝ)) := by
  have A := (potential_approx 2 p q).trans (potential_error_le_of_z4 2 p q)
  change |Julia.value c y - 1/‖y‖| ≤ _ at A
  have Y : 0 < ‖y‖ := by linarith
  have E : ‖y‖ * (Julia.value c y - 1/‖y‖) = ‖y‖ * Julia.value c y - 1 := by field_simp
  rw [← E,abs_mul,abs_of_pos Y]
  refine (mul_le_mul_of_nonneg_left A Y.le).trans_eq ?_
  rw [show (1.864:ℝ) = (1:ℝ) + 0.864 by norm_num,Real.rpow_add Y,Real.rpow_one,
    Real.rpow_neg Y.le]
  field_simp

public lemma normalized (p : 4 ≤ ‖y‖) (q : ‖c‖ ≤ ‖y‖) :
    1/8 ≤ ‖y‖ * Julia.value c y ∧ ‖y‖ * Julia.value c y ≤ 2 := by
  have A := asymptotic p q
  have B : ‖y‖ ^ (-(0.864:ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ ‖y‖ by linarith)
      (show (-(0.864:ℝ)) ≤ 0 by norm_num)
  constructor <;> linarith only [B,(abs_le.mp A).1,(abs_le.mp A).2]
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
