module

public import MandelbrotArea.CoreCutoffBasic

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

public import Mathlib.MeasureTheory.Function.Jacobian

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutting off the field without changing the core at high density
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
  {J₀ Lₛ : ℂ → ℂ}

  {G B₀ : ℂ → ℂ}
  {N T : Set ℂ} {χ : ℂ → ℝ}

/-- Fade out the differential field where the logarithmic density is low. -/
@[expose] public def weighted (P : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  Real.smoothTransition (logDensity P z - s) • field P z

/-- The inner mask vanishes on a neighborhood of the holes. -/
@[expose] public def masked (P : ℂ → ℂ) (s : ℝ) (χ : ℂ → ℝ) (z : ℂ) : ℂ :=
  χ z • weighted P s z

public theorem Projection.weighted_smooth (p₀ : Projection U P) (o : IsOpen U)
    (s : ℝ) (i : z ∈ U) : ContDiffAt ℝ 1 (weighted P s) z := by
  have d := (p₀.smooth_log o i).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  exact (Real.smoothTransition.contDiffAt.comp z (d.sub contDiffAt_const)).smul
    (p₀.smooth_field o i)

public theorem weighted_one (h : 1 < logDensity P z - s) :
    weighted P s z = field P z := by
  rw [weighted,Real.smoothTransition.one_of_one_le h.le,one_smul]

public theorem masked_zero (i : logDensity P z - s < 0) (χ : ℂ → ℝ) :
    masked P s χ z = 0 := by
  rw [masked,weighted,Real.smoothTransition.zero_of_nonpos i.le,zero_smul,smul_zero]

public theorem InnerCut.off {S : Layout Idx} (h : InnerCut S χ) (s : ℝ) (i : z ∈ S.regionᶜ) :
    masked S.proj s χ =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [h.near_holes z i] with w j
  rw [masked,j,zero_smul]

public theorem InnerCut.on_core {S : Layout Idx} (h : InnerCut S χ) (s : ℝ)
    (i : z ∈ S.core) : masked S.proj s χ =ᶠ[𝓝 z] weighted S.proj s := by
  filter_upwards [h.near_core z i] with w j
  rw [masked,j,one_smul]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
