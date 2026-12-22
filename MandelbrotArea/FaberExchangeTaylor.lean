module

public import MandelbrotArea.FaberExchangeMap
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
# Analytic representatives of every formal odd entry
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


public lemma combined (s : ℕ → ℂ → ℂ) (j l : ℕ) :
    block s j l = fun z ↦ block (fun i ↦ s i z) j l := by
  funext z
  exact block_map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z) s j l

public lemma holomorphic {s : ℕ → ℂ → ℂ} (a : ∀ i, AnalyticAt ℂ (s i) z) (j l : ℕ) :
    AnalyticAt ℂ (fun w ↦ block (fun i ↦ s i w) j l) z := by
  rw [← combined]
  let g : ℕ → analyticRing z := fun i ↦ ⟨s i,a i⟩
  have e : (block g j l).val = block s j l :=
    block_map (analyticRing z).subtype g j l
  rw [← e]
  exact (block g j l).property

public lemma taylor_block {s : ℕ → ℂ → ℂ} (a : ∀ i, AnalyticAt ℂ (s i) 0) (j l : ℕ) :
    atOrigin (fun z ↦ block (fun i ↦ s i z) j l) =
      block (fun i ↦ atOrigin (s i)) j l := by
  rw [← combined]
  let g : ℕ → analyticRing 0 := fun i ↦ ⟨s i,a i⟩
  have e : (block g j l).val = block s j l :=
    block_map (analyticRing 0).subtype g j l
  rw [← e]
  exact block_map taylor g j l

@[expose] public def normalized (j l : ℕ) (z : ℂ) :=
  block (fun i ↦ regular i z) j l

@[expose] public def plain (j l : ℕ) (c : ℂ) :=
  block (fun i ↦ polynomial i c) j l

public theorem taylor_normalized (j l : ℕ) : atOrigin (normalized j l) = table j l := by
  have b : (fun i ↦ atOrigin (regular i)) = layer := by
    funext i
    ext k
    rw [atOrigin,coeff_mk,taylor_coeff]
  unfold normalized
  rw [taylor_block (s:=regular) (fun i ↦ (expansion i).regular _ (mem_ball_self one_pos)),b]
  rfl
end Exchange
end
end MandelbrotArea.Faber
