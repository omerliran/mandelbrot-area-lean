module

public import MandelbrotArea.TraceTubeRows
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
# Uniform horizontal slice bounds for actual polynomial iterates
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

/-- All earlier values are bounded when the terminal one is. -/
public lemma confined (e : ‖c‖ ≤ 3) (l : m ≤ n) (p : ‖(quad c)^[n] z‖ ≤ 1) :
    Confined c z m := by
  intro i w
  have a : i ≤ n := w.trans l
  clear w l
  have g : ‖(quad c)^[n] z‖ ≤ 3 := p.trans (by norm_num)
  clear p
  induction n,a using Nat.le_induction with
  | base => exact g
  | succ n _ ih =>
    refine ih ?_
    have p := g
    rw [iterate_succ_apply',quad] at p
    have h := norm_sub_le ((quad c)^[n] z ^ 2 + c) c
    rw [add_sub_cancel_right,norm_pow] at h
    by_contra! k
    nlinarith only [p,h,e,k]

/-- An indicator for the uniform unit disk, pulled back at depth n. -/
@[expose] public def diskMass (n : ℕ) (c z : ℂ) :=
  if ‖(quad c)^[n] z‖ ≤ 1 then (1:ℝ≥0∞) else 0

@[expose] public def phase (n : ℕ) (c z : ℂ) : ℝ≥0∞ :=
  diskMass n c z * jac (mulAt c z n)

@[expose] public def param (n : ℕ) (c z : ℂ) : ℝ≥0∞ :=
  diskMass n c z * jac (response c z n)

public lemma phase_set (n : ℕ) (c : ℂ) (S : Set ℂ) :
    (∫⁻ z in S, phase n c z) =
      ∫⁻ z in {z | ‖(quad c)^[n] z‖ ≤ 1} ∩ S, jac (deriv ((quad c)^[n]) z) := by
  have b : MeasurableSet {z | ‖(quad c)^[n] z‖ ≤ 1} :=
    measurableSet_le ((joint n).comp (continuous_const.prodMk continuous_id)).norm.measurable
      measurable_const
  rw [← setLIntegral_indicator b]
  apply lintegral_congr
  intro z
  by_cases q : ‖(quad c)^[n] z‖ ≤ 1 <;>
    simp [q,Set.indicator,phase,mulAt,diskMass,(state c z n).2.deriv]

public theorem slice (n : ℕ) (z : ℂ) :
    (∫⁻ c, param n c z) ≤ (2:ℝ≥0∞)^n * NNReal.pi := by
  let S := {c | ‖(quad c)^[n] z‖ ≤ 1}
  have b : MeasurableSet S := measurableSet_le
    ((joint n).comp (continuous_id.prodMk continuous_const)).norm.measurable measurable_const
  obtain ⟨P,d,e⟩ := in_parameter z n
  have A := polynomial_area P d e (entire z n) b
    (measurableSet_closedBall (x:=(0:ℂ)) (ε:=1))
    (fun c m ↦ mem_closedBall_zero_iff.mpr m)
  rw [Complex.volume_closedBall,ENNReal.ofReal_one,one_pow,one_mul,Nat.cast_pow,Nat.cast_ofNat] at A
  refine le_trans (le_of_eq ?_) A
  rw [← lintegral_indicator b]
  apply lintegral_congr
  intro c
  by_cases q : ‖(quad c)^[n] z‖ ≤ 1 <;>
    simp [q,S,param,diskMass,response,Set.indicator]
end Tube

end
end MandelbrotArea.Periods.Backward
