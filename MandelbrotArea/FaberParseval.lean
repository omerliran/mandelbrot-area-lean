module

public import MandelbrotArea.FaberPolarize
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Faber coefficients give every mixed area moment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
public lemma Dirichlet.integrable (h : Dirichlet u) :
    IntegrableOn (fun z ↦ conj (deriv u z)*deriv u z) (ball (0:ℂ) 1) :=
  product_finite h.analytic h.analytic measurableSet_ball h.finite h.finite

public lemma Dirichlet.polarize_pair (h : Dirichlet u) (k : Dirichlet v) :
    polarize (pairing (ball (0:ℂ) 1) u u) (pairing (ball (0:ℂ) 1) v v)
      (pairing (ball (0:ℂ) 1) (Faber.mix u v 1) (Faber.mix u v 1))
      (pairing (ball (0:ℂ) 1) (Faber.mix u v I) (Faber.mix u v I)) =
        pairing (ball (0:ℂ) 1) u v := by
  unfold pairing
  rw [integrate_polarize h.integrable k.integrable
    (h.mix k 1).integrable (h.mix k I).integrable]
  apply setIntegral_congr_fun measurableSet_ball
  intro z e
  simp only [mix_deriv (h.analytic _ e) (k.analytic _ e)]
  simpa only [one_mul] using recover 1 (deriv u z) (deriv v z)

public theorem Dirichlet.mixed (h : Dirichlet u) (k : Dirichlet v) :
    HasSum (entry u v) (pairing (ball (0:ℂ) 1) u v) := by
  have p := ((h.mix k 1).diagonal.sub h.diagonal).sub k.diagonal
  have q := ((h.mix k I).diagonal.sub h.diagonal).sub k.diagonal
  rw [← h.polarize_pair k]
  exact ((p.sub (q.mul_left I)).div_const 2).congr_fun fun j ↦ (h.polarize_coeff k j).symm

public theorem Row.series (H : Row P d u) (K : Row Q m v) (l : m ≤ d) :
    HasSum (entry u v) ((π:ℂ)*((m:ℂ)*0^(d-m)) - pairing MandelbrotArea.M P Q) := by
  rw [← H.identity K l,add_sub_cancel_left]
  exact H.dirichlet.mixed K.dirichlet
end
end MandelbrotArea.Faber
