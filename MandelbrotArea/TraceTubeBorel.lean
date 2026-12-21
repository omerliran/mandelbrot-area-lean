module

public import MandelbrotArea.TraceTubeDebit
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
# Measurable stopping pieces and the two polynomial densities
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

public lemma measurable_diskMass (n : ℕ) : Measurable (uncurry (diskMass n)) :=
  Measurable.ite (measurableSet_le (joint n).norm.measurable measurable_const)
    measurable_const measurable_const

public lemma measurable_phase (n : ℕ) : Measurable (uncurry (phase n)) :=
  (measurable_diskMass n).mul (((vertical n).norm.pow 2).measurable.ennreal_ofReal)

public lemma measurable_param (n : ℕ) : Measurable (uncurry (param n)) :=
  (measurable_diskMass n).mul (((horizontal n).norm.pow 2).measurable.ennreal_ofReal)

/-- Stopping pieces may overlap. The caps suffice for the estimates
and avoid arbitrary choices of a stopping rule across parameters. -/
@[expose] public def cut (c z : ℂ) (h m j : ℕ) (b : ℝ) := {x : ℂ |
  x ∈ ball z (radius h) ∧ Confined c x (depth h) ∧ Clear c x m ((scale h)^128) ∧
  1 ≤ loss h j * ‖mulAt c x m‖ ∧ ‖(quad c)^[m] x‖ ≤ b}

public lemma borel (c z : ℂ) (h m j : ℕ) (b : ℝ) :
    MeasurableSet (cut c z h m j b) := by
  have v (i : ℕ) : Continuous (fun x ↦ ‖(quad c)^[i] x‖) :=
    ((joint i).comp (continuous_const.prodMk continuous_id)).norm
  have A : MeasurableSet {x | Confined c x (depth h)} := by
    simp only [Confined,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (v i).measurable measurable_const
  have B : MeasurableSet {x | Clear c x m ((scale h)^128)} := by
    simp only [Clear,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (v i).measurable
  exact measurableSet_ball.inter (A.inter (B.inter
    ((measurableSet_le measurable_const (measurable_const.mul
      ((vertical m).comp (continuous_const.prodMk continuous_id)).norm.measurable)).inter
      (measurableSet_le (v m).measurable measurable_const))))

public theorem cut_inj (u : m ≤ depth h) (c z : ℂ) (j : ℕ) (b : ℝ) :
    InjOn ((quad c)^[m]) (cut c z h m j b) := by
  rintro x ⟨a,p,g,_⟩ y ⟨b,q,_⟩
  exact injective u p q g (mem_ball.mp a) (mem_ball.mp b)
end Tube

end
end MandelbrotArea.Periods.Backward
