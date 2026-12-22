module

public import MandelbrotArea.FaberExchangeRecover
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

public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The odd matrix commutes with coefficient ring maps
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
namespace Exchange
open Symbol Lacunary
open Grunsky (canonical plan lower head)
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

local notation "PP" => PowerSeries PS
local notation "Y" => (PowerSeries.X : PP)
variable {Δ Λ Γ : PP} {r' s' t₂ l' a' : ℕ}


variable {𝕜 𝕝 : Type} [CommRing 𝕜] [CommRing 𝕝]

/-- The operations below commute with passage to Taylor series and
with point evaluation on the common disk. -/
public lemma plan_map (h : 𝕜 →+* 𝕝) (F : PowerSeries 𝕜) (s : ℕ → 𝕜) (d : ℕ) :
    PowerSeries.map h (plan F d s) = plan (PowerSeries.map h F) d (fun i ↦ h (s i)) := by
  induction d generalizing s with
  | zero => rw [plan,plan,map_zero]
  | succ d ih =>
    have a : Grunsky.lower (PowerSeries.map h F) (d+1) (fun i ↦ h (s i)) =
        fun i ↦ h (Grunsky.lower F (d+1) s i) := by
      funext i
      unfold Grunsky.lower
      rw [← map_pow,coeff_map,map_sub,map_mul]
    rw [plan,plan,a,map_add,map_mul,map_C,map_pow,map_mul,map_X,ih]

public lemma canonical_map (h : 𝕜 →+* 𝕝) (F : PowerSeries 𝕜) (d : ℕ) :
    PowerSeries.map h (canonical F d) = canonical (PowerSeries.map h F) d := by
  simp only [canonical,plan_map,map_pow,map_zero]

@[expose] public def chart (s : ℕ → 𝕜) :=
  PowerSeries.expand 2 (by decide) (PowerSeries.mk s)

@[expose] public def block (s : ℕ → 𝕜) (j l : ℕ) :=
  cf ((2*j+1)+(2*l+1)) (canonical (chart s) (2*j+1))

public lemma block_map (h : 𝕜 →+* 𝕝) (s : ℕ → 𝕜) (j l : ℕ) :
    h (block s j l) = block (fun i ↦ h (s i)) j l := by
  have e : PowerSeries.map h (PowerSeries.mk s) = PowerSeries.mk (fun i ↦ h (s i)) := by
    ext i
    rw [coeff_map,coeff_mk,coeff_mk]
  rw [block,← coeff_map,canonical_map,chart,map_expand,e]
  rfl

public lemma table_eq (j l : ℕ) : table j l = block layer j l := rfl
end Exchange
end
end MandelbrotArea.Faber
