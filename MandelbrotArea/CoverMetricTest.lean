module

public import MandelbrotArea.CoverMetricPull
public import MandelbrotArea.CoverMetricBound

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
# Test disks give an outer cutoff on the log density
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


/-- A holomorphic test disk bounds the density at its center. -/
public theorem Projection.test (p₀ : Projection U P) (o : IsOpen U)
    (f : ℂ → ℂ) (a : AnalyticOnNhd ℂ f disk) (m : MapsTo f disk U) :
    density P (f 0) * ‖deriv f 0‖ ≤ 2 := by
  obtain ⟨i,e⟩ := p₀.sheet (m center_disk)
  obtain ⟨v,h,-⟩ := p₀.lift o open_disk disk_simple a m center_disk i e
  have b : P ∘ v =ᶠ[𝓝 (0:ℂ)] f := by
    filter_upwards [open_disk.mem_nhds center_disk] with w l using h.over w l
  have l := h.into center_disk
  have r := disk_contract h.analytic h.into center_disk
  rw [← b.deriv_eq,deriv_comp _ (p₀.analytic _ l).differentiableAt
    (h.analytic _ center_disk).differentiableAt,norm_mul,← mul_assoc,← h.over _ center_disk,
    p₀.metric o l]
  simpa only [diskDensity,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,div_one] using r

/-- The log density tends to minus infinity along the unbounded end. -/
public theorem Projection.small (p₀ : Projection U P) (o : IsOpen U)
    (k : IsCompact Uᶜ) (t : ℝ) :
    ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → z ∈ U ∧ density P z < Real.exp t :=
  outside_exp (p₀.test o) k t

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
