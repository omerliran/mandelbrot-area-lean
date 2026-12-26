module

public import MandelbrotArea.CoverMetricCayley
public import MandelbrotArea.CoverMetricExp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.AbsMax
public import Ray.Analytic.ConjConj
public import Mathlib.Topology.Piecewise

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public import Ray.Schwarz.SchwarzPick

/-!
# The strip model of the disk density
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

  {R ε : ℝ} {C u v : ℂ → ℂ}

  {δ : ℝ} {A J : Set ℂ}

  {l h₀ α β : ℝ}

  {L₀ R₀ : ℂ}

  {k a₀ : ℝ}

  {p η : ℝ}

  {L₁ R₁ L₂ R₂ : ℂ} {q p₁ q₁ : ℝ}

  {Idx : Type} {𝒞 : Idx → ℂ → ℂ} {Rₛ eₛ : Idx → ℝ} {i j : Idx}


/-- Transfer the density through the exponential and the Cayley chart. -/
public theorem Ends.chart_metric (d : Ends L₀ R₀) (i : z ∈ band 1) :
    diskDensity (unchannel L₀ R₀ z) * ‖deriv (unchannel L₀ R₀) z‖ = bandDensity z := by
  have j := d.to_disk i
  have r : unchannel L₀ R₀ z ≠ R₀ := by
    intro a
    exact (mem_ball_zero_iff.mp j).ne ((congrArg norm a).trans d.right)
  have e : target L₀ R₀ ∘ unchannel L₀ R₀ =ᶠ[𝓝 z] unfoldLevel := by
    filter_upwards [(band_open 1).mem_nhds i] with x m using d.back (unfold_up m).le
  have h := e.deriv_eq
  rw [deriv_comp z (d.target_reg r).differentiableAt (d.unchannel_reg _ i).differentiableAt] at h
  apply mul_right_cancel₀ (unfold_up i).ne'
  rw [unfold_metric i,← h,norm_mul,← d.target_metric j]
  have k : target L₀ R₀ (unchannel L₀ R₀ z) = unfoldLevel z := e.self_of_nhds
  rw [k,mul_right_comm]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
