module

public import MandelbrotArea.TraceWideCover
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
# A common horizontal majorant on the open slices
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ}

public theorem piece (e : ‖c‖ ≤ 3) (l : depth h ≤ n) (z : ℂ) (i : Slot h) :
    (∫⁻ x in tile c z h i, param n c x) ≤ major n h i c := by
  let S := tile c z h i
  let m := length h i
  let j := order h i
  let b := cap h i
  have a : m ≤ depth h := shorter h i
  have C : MeasurableSet S := tile_borel ..
  have K : S ⊆ patch c z h := fun _ w ↦ w.1.2
  have M : S ⊆ cut c z h m j b := fun _ w ↦ w.1.1
  have W : (quad c)^[m] '' S ⊆ closedBall 0 b := by
    rintro _ ⟨x,w,rfl⟩
    exact mem_closedBall_zero_iff.mpr (M w).2.2.2.2
  have J : (∫⁻ x in S, jac (mulAt c x m) * param (n-m) c ((quad c)^[m] x)) ≤
      ∫⁻ w in closedBall (0:ℂ) b, param (n-m) c w := by
    apply le_trans _ (lintegral_mono_set W)
    rw [← sheet_integral (fun x ↦ iterate_entire c m x (mem_univ _)) C
      ((cut_inj a c z j b).mono M)]
    apply le_of_eq
    apply setLIntegral_congr_fun C
    intro x _
    simp only [(state c x m).2.deriv,mulAt]
  have V : Measurable (phase n c) :=
    (measurable_phase n).comp (measurable_const.prodMk measurable_id)
  have D := setLIntegral_mono' (μ:=volume) C
    (fun _ w ↦ transfer (a.trans l) w.2.2.2.1 (M w).2.2.2.1)
  have V₁ : Measurable (fun x ↦ charge (total h) * phase n c x) := measurable_const.mul V
  rw [lintegral_add_left V₁,lintegral_const_mul _ V,
    lintegral_const_mul' _ _ (show charge (loss h j) ≠ ∞ from ENNReal.ofReal_ne_top)] at D
  exact D.trans (add_le_add (mul_le_mul_right
    ((lintegral_mono_set K).trans (phase_bound e l z)) _) (mul_le_mul_right J _))

public theorem local_bound (e : ‖c‖ ≤ 3)
    (l : depth h ≤ n) (z : ℂ) :
    (∫⁻ x in patch c z h, param n c x) ≤ ∑ i : Slot h, major n h i c := by
  let D := {x | ‖(quad c)^[n] x‖ ≤ 1}
  have b : MeasurableSet D :=
    measurableSet_le ((joint n).comp (continuous_const.prodMk continuous_id)).norm.measurable
      measurable_const
  have E : D.indicator (param n c) = param n c := by
    ext x
    by_cases p : x ∈ D
    · exact indicator_of_mem p _
    rw [indicator_of_notMem p]
    change ¬ ‖(quad c)^[n] x‖ ≤ 1 at p
    simp [param,diskMass,p]
  have W := lintegral_iUnion_le (μ:=volume) (tile c z h) (param n c)
  rw [tsum_fintype] at W
  rw [← E,setLIntegral_indicator b]
  exact (lintegral_mono_set (cover e l z)).trans (W.trans
    (Finset.sum_le_sum fun i _ ↦ piece e l z i))
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
