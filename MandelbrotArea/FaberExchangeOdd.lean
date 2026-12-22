module

public import MandelbrotArea.FaberExchangeActual
public import MandelbrotArea.FaberExchangeParity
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
# The reconstruction rows obey the whole inverse identity at typical landings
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


public lemma restrict_odd (a : AnalyticAt ℂ f 0) (s : ℕ → ℂ) (w : atOrigin f = chart s)
    (j l : ℕ) (h : HasSum (fun i : ℕ ↦ conj (Grunsky.matrix f (2*j+1) i) *
      Grunsky.matrix f i (2*l+1)) y) :
    HasSum (fun i : ℕ ↦ conj (Grunsky.matrix f (2*j+1) (2*i+1)) *
      Grunsky.matrix f (2*i+1) (2*l+1)) y := by
  let g := fun i : ℕ ↦ 2*i+1
  have b : Injective (g : ℕ → ℕ) := fun _ _ e ↦ by unfold g at e; omega
  have t (k : ℕ) (e : k ∉ Set.range g) :
      conj (Grunsky.matrix f (2*j+1) k)*Grunsky.matrix f k (2*l+1) = 0 := by
    have u : 2 ∣ k := Classical.byContradiction fun r ↦ e ⟨k/2,by unfold g; omega⟩
    obtain ⟨i,rfl⟩ := u
    rw [even_zero a s w,map_zero,zero_mul]
  exact (b.hasSum_iff t).mpr h

public theorem product :
    ∀ᵐ θ ∂volume.restrict Harmonic.angles, ∀ j l : ℕ,
      HasSum (fun i : ℕ ↦ conj (plain j i (Harmonic.land θ))*plain i l (Harmonic.land θ))
        (if l=j then (1:ℂ) else 0) := by
  filter_upwards [Grunsky.typical_inverse,Harmonic.membership] with θ g v
  intro j l
  have t := g (2*j+1) (2*l+1) (by omega) (by omega)
  simp only [show 2*l+1 = 2*j+1 ↔ l=j by omega] at t
  have u := restrict_odd (Grunsky.julia_analytic v _ (mem_ball_self one_pos)) _
    (coordinates _).symm j l t
  exact u.congr_fun fun i ↦ by rw [plain_eq,plain_eq]
end Exchange
end
end MandelbrotArea.Faber
