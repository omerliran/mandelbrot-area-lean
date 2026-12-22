module

public import MandelbrotArea.FaberMirrorLimit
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
# All analytic remainders have finite Dirichlet integral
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
namespace Mirror
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

public theorem Row.finite (hG : Frame g) (H : Row g P d u) : IntegrableOn (density u) (ball (0:ℂ) 1) := by
  obtain ⟨ρ,p,q,b⟩ := exists_seq_strictMono_tendsto' (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨C,hC⟩ := (H.pair_limit hG H le_rfl p.monotone q b).norm.bddAbove_range
  refine ⟨(density_cont H.analytic).aestronglyMeasurable measurableSet_ball,?_⟩
  rw [hasFiniteIntegral_iff_norm,← exhaust (fun n ↦ (q n).2) b]
  have A : Monotone (fun n ↦ ball (0:ℂ) (ρ n)) := fun _ _ e ↦ ball_subset_ball (p.monotone e)
  rw [setLIntegral_iUnion_of_directed _ A.directed_le]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=C))
  apply iSup_le
  intro n
  have f := ((density_cont H.analytic).mono (closedBall_subset_ball (q n).2)).integrableOn_compact
    (μ:=volume) (isCompact_closedBall (0:ℂ) (ρ n))
  have g := f.mono_set ball_subset_closedBall
  have l := hC (Set.mem_range_self n)
  rw [← ofReal_integral_eq_lintegral_ofReal g.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_self] at l
  have E : (fun z ↦ ‖density u z‖) = density u := by
    funext z
    exact Real.norm_of_nonneg (sq_nonneg _)
  rw [E]
  exact l
end Mirror
end
end MandelbrotArea.Faber
