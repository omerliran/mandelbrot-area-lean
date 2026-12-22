module

public import MandelbrotArea.FaberHardyTrace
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

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Shifted Parseval after multiplication by a monomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Hardy
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {p : ℝ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

public lemma twist (a : Expansion P B d) (q : ℕ) :
    Expansion P (fun z ↦ z^q * B z) (q+d) := by
  refine ⟨a.entire,fun z h ↦ (analyticAt_id.fun_pow _).mul (a.regular z h),?_⟩
  intro z u
  rw [a.relates _ u,pow_add,mul_assoc]

public lemma rotate (a : Expansion P B d) (b : Expansion Q F m) (q : ℕ) :
    (∫ θ in angles, edge P d θ*conj (spin q θ*edge Q m θ)) =
      (2*π:ℝ) • ∑' i, coeff B (i+q)*conj (coeff F i) := by
  have h := (paired a (twist b q)).hasSum
  have t := (hasSum_nat_add_iff' q).mpr h
  have z : ∑ i ∈ range q, coeff B i*conj (coeff (fun z ↦ z^q*F z) i) = 0 := by
    refine Finset.sum_eq_zero fun i e ↦ ?_
    rw [coeff_shift (b.regular _ (mem_ball_self one_pos)),ite_eq_right
      (not_le.mpr (Finset.mem_range.mp e)),map_zero,mul_zero]
  rw [z,sub_zero] at t
  have e : ∀ θ, spin q θ*edge Q m θ = edge Q (q+m) θ := by
    intro θ
    rw [spin,edge,edge,pow_add,mul_assoc]
  simp_rw [e]
  rw [parseval a (twist b q)]
  congr 1
  refine (HasSum.tsum_eq (t.congr_fun ?_)).symm
  intro i
  rw [coeff_shift (b.regular _ (mem_ball_self one_pos)),ite_eq_left (by omega),
    Nat.add_sub_cancel]
end Hardy
end
end MandelbrotArea.Faber
