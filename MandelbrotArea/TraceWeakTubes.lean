module

public import MandelbrotArea.TraceWeakLimit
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

/-!
# The uniform estimate passes to every weak limit on exterior tubes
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

/-- A weak limit at unbounded depths, supported on the fixed box. -/
public structure Limit (μ : Space) : Prop where
  support : (μ : Measure (ℂ × ℂ)) boxᶜ = 0
  cluster : ∃ L : Filter ℕ, L.NeBot ∧ L ≤ atTop ∧ Tendsto model L (𝓝 μ)

public theorem exists_limit : ∃ μ : Space, Limit μ := by
  obtain ⟨μ,_,a,b⟩ := compact_limit
  exact ⟨μ,by rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,a,ENNReal.coe_zero],b⟩

public lemma open_outside : IsOpen outside := by
  have a : IsClosed M := by rw [M_eq_multibrot];exact isCompact_multibrot.isClosed
  exact isOpen_ball.sdiff a

public lemma open_tube (v : Continuous f) (r : ℝ) : IsOpen (near outside f r) :=
  (open_outside.preimage continuous_fst).inter
    (isOpen_lt (continuous_snd.dist (v.comp continuous_fst)) continuous_const)

variable {μ : Space}

public theorem estimate (H : Limit μ) (v : Continuous f) (y : 0 < h) :
    (μ : Measure (ℂ × ℂ)) (near outside f (radius h)) ≤
      2 * (ENNReal.ofReal (envelope h)*NNReal.pi ^ 2) := by
  obtain ⟨L,l,u,t⟩ := H.cluster
  apply open_bound (open_tube v _) t
  filter_upwards [(eventually_ge_atTop (depth h)).filter_mono u] with n e
  rw [model_eq]
  exact (domination n _).trans (exterior_mass y e v.measurable)

public theorem graphs (H : Limit μ) (j : ℕ) (y : 0 < h) :
    (μ : Measure (ℂ × ℂ)) (near outside (critical j) (radius h)) ≤
      2 * (ENNReal.ofReal (envelope h)*NNReal.pi ^ 2) :=
  estimate H (critical_continuous j) y
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
