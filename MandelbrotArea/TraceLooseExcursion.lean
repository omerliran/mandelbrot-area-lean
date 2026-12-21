module

public import MandelbrotArea.TraceLooseFirst
public import MandelbrotArea.TraceLooseWait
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# First and successive visits with a fixed growth allowance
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
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {T : ℕ}

public theorem arrival (H : Wait L r T) (s : Free c z) (e : ‖c‖ ≤ 3)
    (h : Clear c z n r) (t : ‖(quad c)^[n] z‖ ≤ r) (b : ‖z‖ ≤ 3) (l : 0 < n) :
    r ≤ 12 * L^n * ‖mulAt c z n‖ := by
  have P := H.pos
  have Q := quiet s P (t.trans (by linarith : r ≤ 2*r)) e H.size n
  have A := H.price (Q.count H.steps)
  exact (entry s P h t b l).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) (by norm_num : (32:ℝ) ≤ 512) _).trans A)
      (by norm_num)) (norm_nonneg _))

public theorem excursion (H : Wait L r T) (s : Free c z) (e : ‖c‖ ≤ 3)
    (u : ‖z‖ ≤ r) (v : ‖(quad c)^[m] z‖ ≤ r) (l : 0 < m)
    (h : ∀ j, 0 < j → j < m → r ≤ ‖(quad c)^[j] z‖) :
    ‖z‖ ≤ L^m * r * ‖mulAt c z m‖ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have P := H.pos
  have Q := quiet s P (v.trans (by linarith : r ≤ 2*r)) e H.size (n+1)
  have a := Q z (by linarith only [u,P]) (n+1) l le_rfl (by linarith only [v,P])
  have y := H.discharge (k:=(posts c r n).card) (n:=n+1)
    (((Q.mono (Nat.le_succ _) le_rfl).count H.steps).trans
      (Nat.div_le_div_right (Nat.le_succ _))) a
  refine (first_factor s P u v ?_).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right y P.le) (norm_nonneg _))
  intro j b
  rw [← iterate_succ_apply]
  exact h _ (Nat.succ_pos _) (Nat.succ_lt_succ b)
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
