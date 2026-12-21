module

public import MandelbrotArea.FaberPair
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
# Finite Dirichlet series from the diagonal disk formula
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
public structure Dirichlet (u : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ u (ball 0 1)
  finite : IntegrableOn (density u) (ball (0:ℂ) 1)

public lemma Row.dirichlet (H : Row P d u) : Dirichlet u := ⟨H.analytic,H.finite⟩

public lemma Dirichlet.real_sum (h : Dirichlet u) :
    HasSum (fun j : ℕ ↦ π * j * ‖coeff u j‖^2)
      (∫ z in ball (0:ℂ) 1, density u z) := by
  have a := energy_series h.analytic
  have E : ENNReal.ofReal (∫ z in ball (0:ℂ) 1, density u z) = energy u :=
    ofReal_integral_eq_lintegral_ofReal h.finite (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have p : 0 ≤ ∫ z in ball (0:ℂ) 1, density u z := integral_nonneg fun _ ↦ sq_nonneg _
  have f := ENNReal.hasSum_toReal (show
      (∑' j : ℕ, ENNReal.ofReal (π * j * ‖coeff u j‖^2)) ≠ ⊤ by
        rw [← a,← E];exact ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
    ← a,← E,ENNReal.toReal_ofReal p] at f
  exact f.congr_fun fun _ ↦ (ENNReal.toReal_ofReal (by positivity)).symm

@[expose] public def entry (u v : ℂ → ℂ) (j : ℕ) :=
  (π:ℂ)*j * (conj (coeff u j)*coeff v j)

public theorem Dirichlet.diagonal (h : Dirichlet u) :
    HasSum (entry u u) (pairing (ball (0:ℂ) 1) u u) := by
  rw [pair_self]
  refine (Complex.hasSum_ofReal.mpr h.real_sum).congr_fun fun j ↦ ?_
  simp only [entry,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul,Complex.ofReal_natCast]
end
end MandelbrotArea.Faber
