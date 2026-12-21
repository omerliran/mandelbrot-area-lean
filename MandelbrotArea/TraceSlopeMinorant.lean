module

public import MandelbrotArea.TraceSlopeZero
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
# No nonzero common lower measure in the parameter disk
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
namespace Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p : P} {I : Filter ℕ}

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

public lemma gate_bound [IsFiniteMeasure ν] (H : System μ V)
    (r : ∀ w, ν ≤ limitMeasure V (1,w)) (u : 0 < h) :
    ν (Wide.domain ∩ Gate h) ≤ small h := by
  have a := budget_zero.add (tendsto_const_nhds (x:=small h))
  rw [zero_add] at a
  refine ge_of_tendsto a ?_
  filter_upwards [self_mem_nhdsWithin] with x l
  exact global_bound H r u l

/-- A measure below every unnormalized directional measure in a
nonvertical direction must vanish in the parameter disk. -/
public theorem minorant [IsFiniteMeasure ν] (H : System μ V)
    (r : ∀ w, ν ≤ limitMeasure V (1,w)) :
    ν Wide.domain = 0 := by
  apply le_antisymm _ bot_le
  refine ge_of_tendsto small_zero ?_
  filter_upwards [Fiber.full,eventually_gt_atTop 0] with h g u
  have a : Wide.domain ≤ᵐ[ν] Wide.domain ∩ Gate h := by
    have d : ν ≪ (μ : Measure P) := by
      intro S v
      have y := (H.repr _ (inside (1,0))).dominated S
      have z := le_antisymm (y.trans v.le) bot_le
      apply le_antisymm _ bot_le
      refine (r 0 S).trans ?_
      rw [limitMeasure,Measure.smul_apply,smul_eq_mul,z,mul_zero]
      exact le_rfl
    apply d.ae_le
    filter_upwards [g H.trace] with x b e using
      ⟨e,b (mem_ball_zero_iff.mp e).le⟩
  exact (measure_mono_ae a).trans (gate_bound H r u)
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
