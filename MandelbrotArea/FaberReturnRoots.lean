module

public import MandelbrotArea.FaberReturnShadow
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

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# All shifted critical roots counted with multiplicity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Return
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

open Polynomial
open Periods.CenterCount (poly eval_poly at_zero)

@[expose] public def shiftPoly (n : ℕ) (w : ℂ) := poly n 0 - C w
@[expose] public def roots (n : ℕ) (w : ℂ) := (shiftPoly n w).roots.toList

public lemma shift_monic (n : ℕ) (w : ℂ) :
    (shiftPoly n w).Monic ∧ (shiftPoly n w).natDegree = 2^n := by
  have h := Periods.CenterCount.degree (Nat.zero_le n)
  have a : (C w).natDegree < (poly n 0).natDegree := by
    rw [natDegree_C,h.2]
    positivity
  exact ⟨h.1.sub_of_left (degree_lt_degree a),
    (natDegree_sub_eq_left_of_natDegree_lt a).trans h.2⟩

public lemma shift_eval (n : ℕ) (w z : ℂ) :
    (shiftPoly n w).eval z = critical n z - w := by
  rw [shiftPoly,eval_sub,eval_poly,at_zero,eval_C]

public lemma count (n : ℕ) (w : ℂ) : (roots n w).length = 2^n := by
  rw [roots,Multiset.length_toList,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    (shift_monic n w).2]

public lemma root (h : c ∈ roots n w) : critical n c = w := by
  rw [roots,Multiset.mem_toList,Polynomial.mem_roots (shift_monic _ _).1.ne_zero,
    Polynomial.IsRoot,shift_eval,sub_eq_zero] at h
  exact h

public lemma factorization (n : ℕ) (w z : ℂ) :
    ((roots n w).map (fun c ↦ z-c)).prod = critical n z - w := by
  rw [← shift_eval,(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (shift_monic _ _).1,
    roots,Multiset.prod_map_toList]
end Return
end
end MandelbrotArea.Faber
