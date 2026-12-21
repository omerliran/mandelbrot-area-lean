module

public import MandelbrotArea.TraceDirectionalMinor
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
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The positive directional density is dominated by the trace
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
namespace Directional
open Weak Green
variable {μ τ : Space} {φ ψ : P → ℝ} {e a p : P}
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public lemma expand (e : P) (L : P →L[ℂ] ℂ) :
    L e = e.1 * L (1,0) + e.2 * L (0,1) := by
  have E : e.1 • ((1,0):P) + e.2 • ((0,1):P) = e := by ext <;> simp
  calc
    _ = L (e.1 • ((1,0):P) + e.2 • ((0,1):P)) := by rw [E]
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

public lemma bound (u : ‖e‖ ≤ 1) (L : P →L[ℂ] ℂ) :
    ‖L e‖^2 / 2 ≤ ‖L (1,0)‖^2 + ‖L (0,1)‖^2 := by
  rw [Prod.norm_def,max_le_iff] at u
  have B : ‖L e‖ ≤ ‖L (1,0)‖ + ‖L (0,1)‖ := by
    rw [expand e L]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) u.1)
      (mul_le_of_le_one_left (norm_nonneg _) u.2)
  have A := pow_le_pow_left₀ (norm_nonneg _) B 2
  linarith only [sq_nonneg (‖L (1,0)‖ - ‖L (0,1)‖),A]

@[expose] public def portion (e : P) (n : ℕ) (p : P) :=
  pair e (approxGreen n) p / 8

public lemma portion_eq (e : P) (n : ℕ) (p : P) :
    portion e n p = ((2:ℝ)^n)⁻¹ * Weak.weight (poly n p) * (‖fderiv ℂ (poly n) p e‖^2 / 2) := by
  have A : pair e (approxGreen n) p = ((2:ℝ)^n)⁻¹ * pair e (radial (poly n)) p := by
    unfold pair approxGreen
    rw [scalar (Green.regular (Green.polynomial n)),scalar (Green.regular (Green.polynomial n)),mul_add]
  rw [portion,A,pair_radial (Green.polynomial _)]
  ring

public lemma positive (e : P) (n : ℕ) (p : P) : 0 ≤ portion e n p := by
  rw [portion_eq,Weak.weight]
  positivity

public lemma majorant (u : ‖e‖ ≤ 1) (n : ℕ) (p : P) :
    portion e n p ≤ density n p := by
  have h := bound u (fderiv ℂ (poly n) p)
  rw [Green.left,Green.right] at h
  rw [portion_eq,density]
  exact mul_le_mul_of_nonneg_left h (by unfold Weak.weight;positivity)

@[expose] public def sequence (e : P) (n : ℕ) :=
  ((volume : Measure P).withDensity (fun x ↦ ENNReal.ofReal (portion e n x))).restrict box

public lemma dominated (u : ‖e‖ ≤ 1) (n : ℕ) :
    sequence e n ≤ (model n : Measure P) :=
  Measure.restrict_mono_measure (withDensity_mono
    (Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal (majorant u n x))) box
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
