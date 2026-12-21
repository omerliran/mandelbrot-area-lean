module

public import MandelbrotArea.FaberLacunaryCentral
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
# All formal inverse layers are homogeneous
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Lacunary
open Symbol
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

open PowerSeries
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
variable {U V W G H : PS} {u₀ v₀ : ℕ → PS} {p' q L t' : ℕ}

open Periods.Susceptibility (atOrigin origin_mul)
local notation "A" => cascadeSeries 0

public theorem form_layer (l : ℕ) : Form l (layer l) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    cases l with
    | zero => rw [layer_zero];exact .one
    | succ l =>
      unfold layer
      rw [step]
      apply Form.scale
      apply Form.sub
      · apply Form.sub
        · split
          · next e =>
            have a := (form_X ((l+1)/2)).mul (ih ((l+1)/2) (by omega))
            rwa [show (l+1)/2 + (l+1)/2 = l+1 by omega] at a
          exact .zero _
        · split
          · next e => subst l;exact form_A
          exact .zero _
      apply Form.sum
      intro i a
      have c := Finset.mem_range.mp a
      have b := (ih (i+1) (by omega)).mul (ih (l-i) (by omega))
      rwa [show i+1+(l-i)=l+1 by omega] at b

public lemma cascade_form (n : ℕ) : Form (2^n) (cascadeSeries n) := by
  obtain ⟨p,U,h,b,c⟩ := cascade_factor n
  rw [b,← c]
  exact h.right

public theorem moment (a : Form m U) (p : 0 < k) (n : ℕ) :
    cf (2^n*k+m) (speed*U*(cascadeSeries n)^k) = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨r,V,h,b,c⟩ := cascade_factor n
  have e := (((cascade_form n).pow l).mul h).mul a
  have y := e.central_mul 1 one_pos
  rw [Nat.mul_succ,show 2^n*l+2^n+m=1+(2^n*l+r+m) by omega,pow_succ]
  convert y using 2
  rw [b];ring
end Lacunary
end
end MandelbrotArea.Faber
