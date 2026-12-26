module

public import MandelbrotArea.CoverMetricPick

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
# The covering metric does not depend on the chosen preimage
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


/-- Different choices over a point give the same metric. -/
public theorem Projection.metric (p₀ : Projection U P) (o : IsOpen U) (i : z ∈ disk) :
    density P (P z) * ‖deriv P z‖ = diskDensity z := by
  let a := invFunOn P disk (P z)
  obtain ⟨l,k⟩ := p₀.sheet (p₀.into i)
  obtain ⟨g,d,h⟩ := p₀.transitive o i l k
  have e : P ∘ g =ᶠ[𝓝 z] P := by
    filter_upwards [open_disk.mem_nhds i] with w j using d.over w j
  have t := e.deriv_eq
  rw [deriv_comp z (p₀.analytic _ (d.map.bij.mapsTo i)).differentiableAt
    (d.map.analytic _ i).differentiableAt,h] at t
  have u := disk_isometry d.map i
  rw [h] at u
  change diskDensity a / ‖deriv P a‖ * ‖deriv P z‖ = diskDensity z
  rw [← t,norm_mul,← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (p₀.reg o l))]
  exact u

public theorem Projection.positive (p₀ : Projection U P) (o : IsOpen U) (i : z ∈ U) :
    0 < density P z := by
  have j := (p₀.sheet i).1
  exact div_pos (diskDensity_pos j) (norm_pos_iff.mpr (p₀.reg o j))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
