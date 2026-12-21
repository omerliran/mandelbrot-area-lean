module

public import MandelbrotArea.TraceWeakEscape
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
# Uniform majorants for the clipped logarithm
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

@[expose] public def kernel (h : ℕ) (x : (ℂ × ℂ) × ℂ) : ℝ :=
  Real.log (max (radius h) (dist x.1.2 x.2) * Julia.value x.1.1 x.2)

public lemma continuous_kernel (h : ℕ) : Continuous (kernel h) :=
  ((continuous_const.max ((continuous_snd.comp continuous_fst).dist continuous_snd)).mul
    (continuous_value.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).log
      fun x ↦ (mul_pos (lt_max_of_lt_left (positive h)) (Julia.value_pos x.1.1 x.2)).ne'

public lemma far (v : ‖c‖ ≤ 4) (w : ‖z‖ ≤ 4) (u : 8 ≤ ‖y‖) (h : ℕ) :
    |kernel h ((c,z),y)| ≤ max (-Real.log (1/16)) (Real.log 4) := by
  have T := normalized (show 4 ≤ ‖y‖ by linarith) (v.trans (by linarith))
  have D := abs_le.mp (offset z y)
  have I : ‖y‖/2 ≤ max (radius h) (dist z y) :=
    le_max_of_le_right (by linarith only [w,u,D.1])
  have J : max (radius h) (dist z y) ≤ 2*‖y‖ :=
    max_le (by linarith only [unit h,u]) (by linarith only [D.2,w,u])
  have A : 1/16 ≤ max (radius h) (dist z y) * Julia.value c y := by
    linarith only [T.1,mul_le_mul_of_nonneg_right I (Julia.value_pos c y).le]
  have B : max (radius h) (dist z y) * Julia.value c y ≤ 4 := by
    linarith only [T.2,mul_le_mul_of_nonneg_right J (Julia.value_pos c y).le]
  apply abs_le.mpr
  exact ⟨neg_le.mp (le_max_of_le_left (neg_le_neg
    (Real.log_le_log (by norm_num) A))),le_max_of_le_right
      (Real.log_le_log ((by norm_num : (0:ℝ) < 1/16).trans_le A) B)⟩

public theorem uniform_kernel (h : ℕ) : ∃ C : ℝ, ∀ x ∈ box, ∀ y : ℂ,
    |kernel h (x,y)| ≤ C := by
  obtain ⟨C,H⟩ := (compact_box.prod (isCompact_closedBall (0:ℂ) 8)).exists_bound_of_continuousOn
    (continuous_kernel h).continuousOn
  refine ⟨max C (max (-Real.log (1/16)) (Real.log 4)),?_⟩
  intro x v y
  rcases le_total ‖y‖ 8 with p|p
  · exact le_max_of_le_left (H (x,y) ⟨v,mem_closedBall_zero_iff.mpr p⟩)
  exact le_max_of_le_right (far (mem_closedBall_zero_iff.mp v.1)
    (mem_closedBall_zero_iff.mp v.2) p h)
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
