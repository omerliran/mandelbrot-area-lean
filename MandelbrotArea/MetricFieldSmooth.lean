module

public import MandelbrotArea.MetricFieldFormula
public import MandelbrotArea.MetricFieldCurvature
public import MandelbrotArea.MetricFieldBranch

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
# The field is continuously differentiable and recovers the area density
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


  {H₀ H₁ : ℂ → ℝ} {A₀ : ℂ}

public theorem Projection.smooth_log (p₀ : Projection U P) (o : IsOpen U) (i : z ∈ U) :
    ContDiffAt ℝ 2 (logDensity P) z := by
  obtain ⟨v,a,e,q,-,l⟩ := p₀.log_branch o i
  exact (chartLog_smooth a (by rw [e]; exact center_disk) q).congr_of_eventuallyEq l

/-- Regularity on the full exterior, including the entire middle lines. -/
public theorem Projection.smooth_field (p₀ : Projection U P) (o : IsOpen U) (i : z ∈ U) :
    ContDiffAt ℝ 1 (field P) z := by
  obtain ⟨v,a,e,q,-,l⟩ := p₀.log_branch o i
  have j : v z ∈ disk := by rw [e]; exact center_disk
  have b := ((preSchwarz_reg a q).contDiffAt (n := 1)).restrict_scalars ℝ
  exact (b.add (correction_smooth a j)).congr_of_eventuallyEq (field_chart a e q l)

/-- Liouville's equation for the logarithm of the density in the plane. -/
public theorem Projection.bar_field (p₀ : Projection U P) (o : IsOpen U) (i : z ∈ U) :
    Faber.bar (field P) z = (density P z ^ 2 : ℝ) := by
  obtain ⟨v,a,e,q,b,l⟩ := p₀.log_branch o i
  have r := bar_chart a e q
  rw [Faber.bar,(field_chart a e q l).fderiv_eq]
  rw [Faber.bar] at r
  rw [r,b]
  push_cast
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
