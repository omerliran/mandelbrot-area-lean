module

public import MandelbrotArea.FaberMirrorBalance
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
# Limiting Dirichlet pairing for two rows of one chart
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

/-- The limit is obtained from an absolutely integrable exterior term, even
before establishing any energy bound on the holomorphic remainders. -/
public theorem Row.pair_limit (hG : Frame g) (H : Row g P d u) (K : Row g Q m v) (l : m ≤ d)
    (p : Monotone ρ) (q : ∀ n, ρ n ∈ Ioo (1/2) 1) (b : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun n ↦ pairing (ball (0:ℂ) (ρ n)) u v) atTop
      (𝓝 ((π:ℂ)*((m:ℂ)*0^(d-m)) - pairing (region g) P Q)) := by
  obtain ⟨F,E⟩ := hG.transport H.entire K.entire
  have T := disk_integral p (fun n ↦ (q n).2) b F
  rw [E] at T
  have L := (T.add (tendsto_const_nhds (x:=2*π) |>.smul (main_limit b d m))).div_const (2:ℂ)
  rw [show (-(2*pairing (region g) P Q) + (2*π) • ((m:ℂ)*0^(d-m)))/2 =
    (π:ℂ)*((m:ℂ)*0^(d-m)) - pairing (region g) P Q by
      rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]; ring] at L
  apply L.congr'
  filter_upwards with n
  rw [← H.balance hG K l (q n).1.le (q n).2]
  ring
end Mirror
end
end MandelbrotArea.Faber
