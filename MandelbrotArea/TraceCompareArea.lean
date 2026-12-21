module

public import MandelbrotArea.TraceCompareProject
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

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Power control by ordinary parameter area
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

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

public lemma project_lt (H : System μ V) (d : volume S < B) :
    vert V (S ×ˢ (univ : Set ℂ)) ≤ (NNReal.pi : ℝ≥0∞) * B := by
  obtain ⟨O,e,p,b⟩ := S.exists_isOpen_lt_of_lt _ d
  obtain ⟨L,l,_,_,W⟩ := H.joint
  refine le_trans (measure_mono (prod_mono e (Subset.refl univ))) ?_
  apply open_bound (p.prod isOpen_univ) (W fiber unit_fiber)
  exact Eventually.of_forall fun n ↦
    (fiber_total n p.measurableSet).trans (mul_le_mul_right b.le _)

public lemma project (H : System μ V) :
    vert V (S ×ˢ (univ : Set ℂ)) ≤ (NNReal.pi : ℝ≥0∞) * volume S := by
  by_cases d : volume S = ∞
  · rw [d,ENNReal.mul_top (ENNReal.coe_ne_zero.mpr
      (ne_of_gt (show 0 < NNReal.pi from Real.pi_pos)))]
    exact le_top
  have y : Tendsto (fun h ↦ ENNReal.ofReal (radius h)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal shrinking
  have e := tendsto_const_nhds (x:=volume S) |>.add y
  rw [add_zero] at e
  apply ge_of_tendsto (ENNReal.Tendsto.const_mul e (Or.inr ENNReal.coe_ne_top))
  refine Eventually.of_forall fun i ↦ project_lt H ?_
  exact ENNReal.lt_add_right d (ENNReal.ofReal_pos.mpr (Weak.positive i)).ne'

public theorem area_law (p q : ℕ) (u : 0 < q) (e : 257*q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Space} {V : Family}, System μ V →
      ∀ {S : Set ℂ}, S ⊆ ball 0 3 →
        (horiz V).real (S ×ˢ (univ : Set ℂ)) ^ p ≤ C * volume.real S ^ q := by
  obtain ⟨C,a,T⟩ := power p q u e
  refine ⟨C*(NNReal.pi:ℝ)^q,mul_pos a (pow_pos Real.pi_pos _),?_⟩
  intro μ V H S v
  have y := (measure_mono (μ:=volume) v).trans_lt measure_ball_lt_top
  have g : (vert V).real (S ×ˢ (univ : Set ℂ)) ≤ (NNReal.pi:ℝ) * volume.real S := by
    have z := ENNReal.toReal_mono (show (NNReal.pi:ℝ≥0∞)*volume S ≠ ∞
      from ENNReal.mul_ne_top ENNReal.coe_ne_top y.ne) (project H)
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at z
    exact z
  refine (T H (K:=S ×ˢ univ) (fun _ k ↦ v k.1)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg g q) a.le
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
