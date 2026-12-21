module

public import MandelbrotArea.FaberProfileObserve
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
/-!
# One sequence for all the dynamical derivative integrals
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
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

open Periods.Susceptibility (atOrigin origin_one origin_mul origin_scale)

variable {K : ℕ} {ξ ζ : ℕ × ℕ} {U V : ℕ × ℕ → ℝ}

variable {N : ℕ → ℕ}

@[expose] public def signedWeight (Y : ℕ → ℝ) (x : ℕ × ℕ) :=
  Y x.1 * ((x.1:ℝ)+1-x.2)

public lemma allowed (h : ∀ i, |Y i| ≤ 1) (x : ℕ × ℕ) :
    |signedWeight Y x| ≤ weight x := by
  rw [signedWeight,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (h _)).trans
  unfold weight
  exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) x.2],
    by linarith [Nat.cast_nonneg (α:=ℝ) x.1]⟩

public lemma signed_row (Y : ℕ → ℝ) (m : ℕ) :
    HasSum (fun j ↦ signedWeight Y (m,j)*squareNorm (m,j)) (Y m*orbitCost m) := by
  have w := ((expansion (m+1)).identity.neg).mul_left (Y m)
  simp only [neg_neg] at w
  refine w.congr_fun fun j ↦ ?_
  simp only [signedWeight,squareNorm,work,taylor_value,Nat.cast_succ]
  ring

public theorem signed_limit (h : ∀ i, |Y i| ≤ 1) (u : Tendsto N atTop atTop)
    (b : ∀ᶠ n in atTop, N n * N n ≤ shift n) :
    Tendsto (fun n ↦ sample (signedWeight Y) (N n) n)
      atTop (𝓝 (∑' m, Y m*orbitCost m)) := by
  have E := observe (allowed h) u b
  rw [(observe_summable (allowed h)).tsum_prod] at E
  simp_rw [(signed_row Y _).tsum_eq] at E
  exact E

public theorem all_orbits :
    Tendsto (fun n ↦ sample (signedWeight (fun _ ↦ 1)) (side n) n)
      atTop (𝓝 ((∫ z in MandelbrotArea.M, response z)/π)) := by
  rw [response_integral,mul_div_cancel_left₀ _ Real.pi_pos.ne']
  simpa only [one_mul,totalOrbit] using signed_limit
    (Y:=fun _ ↦ 1) (by simp) side_top (Eventually.of_forall side_bound)
end Profile
end
end MandelbrotArea.Faber
