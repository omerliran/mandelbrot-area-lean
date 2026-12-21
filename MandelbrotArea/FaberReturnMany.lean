module

public import MandelbrotArea.FaberReturnRoots
public import MandelbrotArea.FaberReturnJensen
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
# Logarithmic means of products on the parameter disk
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

@[expose] public def many (l : List ℂ) (z : ℂ) :=
  (l.map (fun c ↦ linear c z)).prod

public lemma many_cons (c : ℂ) (l : List ℂ) :
    many (c::l) = fun z ↦ linear c z * many l z := rfl

public lemma many_at (l : List ℂ) : many l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons c l h => simp only [many_cons,linear_at,h,one_mul]

public lemma many_analytic (l : List ℂ) : AnalyticOnNhd ℂ (many l) (ball 0 1) := by
  induction l with
  | nil => exact fun _ _ ↦ analyticAt_const
  | cons c l h => exact fun _ b ↦ (linear_analytic c _ b).mul (h _ b)

public lemma many_value (v : z ≠ 0) (l : List ℂ) :
    many l z = z^l.length * (l.map (fun c ↦ param z - c)).prod := by
  induction l with
  | nil => simp [many]
  | cons c l h =>
    simp only [many_cons,linear_value v,h,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring

public lemma avoid (p : 0 < r) (q : r < 1) (a : AnalyticOnNhd ℂ f (ball 0 1))
    (b : f 0 = 1) :
    ∀ᶠ z in codiscreteWithin (sphere (0:ℂ) |r|), f z ≠ 0 := by
  rcases a.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_ball ..).isPreconnected
    with e|e
  · exact (one_ne_zero (b.symm.trans (e (mem_ball_self one_pos)))).elim
  exact e.filter_mono (codiscreteWithin_mono (sphere_subset_closedBall.trans (incl p q)))

public lemma split (p : 0 < r) (q : r < 1) (a : AnalyticOnNhd ℂ f (ball 0 1))
    (b : f 0 = 1) (d : AnalyticOnNhd ℂ g (ball 0 1)) (e : g 0 = 1) :
    meanLog (fun z ↦ f z*g z) r = meanLog f r + meanLog g r := by
  have u := sphere_subset_closedBall.trans (incl p q)
  unfold meanLog
  rw [← Real.circleAverage_fun_add (a.mono u).meromorphicOn.circleIntegrable_log_norm
    (d.mono u).meromorphicOn.circleIntegrable_log_norm]
  refine Real.circleAverage_congr_codiscreteWithin ?_ p.ne'
  filter_upwards [avoid p q a b,avoid p q d e] with z l t
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr l) (norm_ne_zero_iff.mpr t)]

public lemma many_bound (p : 0 < r) (q : r < 1) (l : List ℂ) :
    meanLog (many l) r ≤ (l.map green).sum := by
  induction l with
  | nil => simp [meanLog,many,Real.circleAverage_const]
  | cons c l h =>
    rw [many_cons,split p q (linear_analytic _) (linear_at _) (many_analytic _) (many_at _),
      List.map_cons,List.sum_cons]
    exact add_le_add (linear_mean p q c) h
end Return
end
end MandelbrotArea.Faber
