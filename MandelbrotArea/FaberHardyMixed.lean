module

public import MandelbrotArea.FaberHardyShift
public import MandelbrotArea.FaberHardyAngular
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
# Orthogonality at every nonnegative relative shift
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

@[expose] public def entry (j k i : ℕ) := coeff (normalized j k) i

public theorem mixed (j l q : ℕ) :
    HasSum (fun k ↦ ∑' i, entry k l (i+q) * conj (entry j k i))
      (if l=j ∧ q=0 then (1:ℂ) else 0) := by
  have h := (integral_total j l q).const_smul (2*π:ℝ)⁻¹
  have p : (2*π:ℝ) ≠ 0 := by positivity
  rw [smul_smul,inv_mul_cancel₀ p,one_smul] at h
  refine h.congr_fun fun k ↦ ?_
  unfold kernel rim
  rw [rotate (expands k l) (expands j k),smul_smul,inv_mul_cancel₀ p,one_smul]
  rfl

local notation "PS" => PowerSeries ℂ
open Periods.Susceptibility (atOrigin)

public lemma coeff_entry (j k i : ℕ) :
    PowerSeries.coeff i (table j k) = entry j k i := by
  rw [← taylor_normalized,atOrigin,PowerSeries.coeff_mk]
  rfl

public lemma coeff_transpose (j k i : ℕ) :
    (2*(k:ℂ)+1)*entry j k i = (2*(j:ℂ)+1)*entry k j i := by
  let : CharZero PS := ⟨fun {x y} e ↦ by
    have a := congrArg (PowerSeries.constantCoeff (R:=ℂ)) e
    rw [map_natCast,map_natCast] at a
    exact_mod_cast a⟩
  have h : ((2*k+1:ℕ):PS)*table j k = ((2*j+1:ℕ):PS)*table k j :=
    Grunsky.symmetry Exchange.origin (Nat.succ_pos (2*j)) (Nat.succ_pos (2*k))
  rw [← map_natCast (PowerSeries.C (R:=ℂ)),← map_natCast (PowerSeries.C (R:=ℂ)) (2*j+1)] at h
  have t := congrArg (PowerSeries.coeff i) h
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,coeff_entry,coeff_entry] at t
  push_cast at t
  exact t
end Hardy
end
end MandelbrotArea.Faber
