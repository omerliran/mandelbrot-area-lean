module

public import MandelbrotArea.TraceTubeBorel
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

/-!
# Horizontal mass on each stopping piece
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

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

@[expose] public def base (n h : ℕ) :=
  charge (total h) * (2*(2:ℝ≥0∞)^(n-depth h)*NNReal.pi)

@[expose] public def tail (n h m j : ℕ) (b : ℝ) (c : ℂ) :=
  charge (loss h j) * ∫⁻ w in closedBall (0:ℂ) b, param (n-m) c w

public theorem piece (u : 0 < h) (s : NoShort c (depth h)) (e : ‖c‖ ≤ 3)
    (l : depth h ≤ n) (a : m ≤ depth h) (z : ℂ) (j : ℕ) (b : ℝ) :
    (∫⁻ x in cut c z h m j b, param n c x) ≤ base n h + tail n h m j b c := by
  let S := cut c z h m j b
  have C : MeasurableSet S := borel ..
  have K : S ⊆ ball z (radius h) := fun _ w ↦ w.1
  have W : (quad c)^[m] '' S ⊆ closedBall 0 b := by
    rintro _ ⟨x,w,rfl⟩
    exact mem_closedBall_zero_iff.mpr w.2.2.2.2
  have J : (∫⁻ x in S, jac (mulAt c x m) * param (n-m) c ((quad c)^[m] x)) ≤
      ∫⁻ w in closedBall (0:ℂ) b, param (n-m) c w := by
    apply le_trans _ (lintegral_mono_set W)
    rw [← sheet_integral (fun x ↦ iterate_entire c m x (mem_univ _)) C
      (cut_inj a c z j b)]
    apply le_of_eq
    apply setLIntegral_congr_fun C
    intro x _
    simp only [(state c x m).2.deriv,mulAt]
  have V : Measurable (phase n c) :=
    (measurable_phase n).comp (measurable_const.prodMk measurable_id)
  have D := setLIntegral_mono' (μ:=volume) C
    (fun _ w ↦ transport s w.2.1 a (a.trans l) w.2.2.1 w.2.2.2.1)
  have V₁ : Measurable (fun x ↦ charge (total h) * phase n c x) := measurable_const.mul V
  rw [lintegral_add_left V₁,lintegral_const_mul _ V,
    lintegral_const_mul' _ _ (show charge (loss h j) ≠ ∞ from ENNReal.ofReal_ne_top)] at D
  exact D.trans (add_le_add (mul_le_mul_right
    ((lintegral_mono_set K).trans (phase_bound u s e l z)) _) (mul_le_mul_right J _))
end Tube

end
end MandelbrotArea.Periods.Backward
