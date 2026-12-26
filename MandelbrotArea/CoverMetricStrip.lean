module

public import MandelbrotArea.CoverMetricCoord
public import MandelbrotArea.CoverMetricPull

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
# The exact density on every normalized strip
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


/-- The projected metric extends across every seam of the cylinder. -/
public theorem Ends.strip_metric (d : Ends L₀ R₀) (p₀ : Projection U P) (o : IsOpen U)
    (i : z ∈ band 1) : density P (projectStrip P L₀ R₀ z) *
      ‖deriv (projectStrip P L₀ R₀) z‖ = bandDensity z := by
  have e : projectStrip P L₀ R₀ =ᶠ[𝓝 z] P ∘ unchannel L₀ R₀ := by
    filter_upwards [(band_open 1).mem_nhds i] with x j using d.project p₀ j
  rw [d.project p₀ i,e.deriv_eq,deriv_comp z
    (p₀.analytic _ (d.to_disk i)).differentiableAt (d.unchannel_reg _ i).differentiableAt,
    norm_mul,← mul_assoc,p₀.metric o (d.to_disk i),d.chart_metric i]

public theorem Ends.strip_ne (d : Ends L₀ R₀) (p₀ : Projection U P) (o : IsOpen U)
    (i : z ∈ band 1) : deriv (projectStrip P L₀ R₀) z ≠ 0 := by
  intro e
  have b := d.strip_metric p₀ o i
  rw [e,norm_zero,mul_zero] at b
  exact (bandDensity_pos i).ne b

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
