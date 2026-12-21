module

public import MandelbrotArea.TraceComparePiece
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
# The residual on a slice of the open set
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
namespace Compare
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

@[expose] public def due (n h : ℕ) (i : Slot h) (c : ℂ) :=
  ((2:ℝ≥0∞)^n)⁻¹ * (ENNReal.ofReal (label h i) *
    ∫⁻ w in closedBall (0:ℂ) (cap h i), param (n-length h i) c w)

public lemma due_borel (n h : ℕ) (i : Slot h) : Measurable (due n h i) :=
  measurable_const.mul (measurable_const.mul
    (Measurable.lintegral_prod_right (measurable_param _)))

public lemma piece_bound (i : Slot h) (e : ‖c‖ ≤ 3) (l : depth h ≤ n) :
    (∫⁻ x in piece c n h i, residual n h (c,x)) ≤ due n h i c := by
  have b := piece_borel c n h i
  have V := allowance i (S:=piece c n h i)
    (fun _ k ↦ ⟨start (confined e l k.1),k.2⟩)
  have J := Fiber.weighted (fun x ↦ iterate_entire c (length h i) x (mem_univ _))
    b (fee_borel ..) (target_borel c n h i) V
  unfold target at J
  rw [lintegral_indicator measurableSet_closedBall] at J
  have D := setLIntegral_mono' (μ:=volume) b (fun _ v ↦ piece_point i e l v)
  rw [lintegral_const_mul' _ _ (by finiteness)] at D
  exact D.trans (mul_le_mul_right J _)

public theorem slice (e : ‖c‖ ≤ 3) (l : 2*depth h ≤ n) :
    (∫⁻ x in {x | (c,x) ∈ Gate h}, residual n h (c,x)) ≤ ∑ i : Slot h, due n h i c := by
  let S := {x | ‖(quad c)^[n] x‖ ≤ 1}
  have b : MeasurableSet S :=
    measurableSet_le ((joint n).comp (continuous_const.prodMk continuous_id)).norm.measurable
      measurable_const
  let G := fun x ↦ residual n h (c,x)
  have E : S.indicator G = G := by
    ext x
    by_cases v : x ∈ S
    · exact indicator_of_mem v _
    rw [indicator_of_notMem v]
    exact (vanish h v).symm
  have K : S ∩ {x | (c,x) ∈ Gate h} ⊆ ⋃ i, piece c n h i := by
    rintro x ⟨a,g⟩
    obtain ⟨i,v⟩ := mem_iUnion.mp (Or.resolve_left g (fun f ↦ f (confined e l a)))
    exact mem_iUnion.mpr ⟨i,a,v⟩
  have W := lintegral_iUnion_le (μ:=volume) (piece c n h) G
  rw [tsum_fintype] at W
  change (∫⁻ x in _, G x) ≤ _
  rw [← E,setLIntegral_indicator b]
  exact (lintegral_mono_set K).trans
    (W.trans (Finset.sum_le_sum fun i _ ↦ piece_bound i e (by omega)))
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
