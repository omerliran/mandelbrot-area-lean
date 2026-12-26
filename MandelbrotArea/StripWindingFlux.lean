module

public import MandelbrotArea.StripWindingIntegral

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
# The signed flux on one period of the middle line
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

/-- The top side contributes a negative real flux. No information about
the field off the middle line is used for this integral. -/
public theorem Layout.top_flux (S : Layout Idx) (i : Idx) (B : ℂ → ℂ)
    (a : ∀ t, B (S.strip i (hline (1/2) t)) = field S.proj (S.strip i (hline (1/2) t))) :
    Complex.I * (∫ t in (0:ℝ)..S.width i,
        Faber.pull (S.strip i) B (hline (1/2) t)) = -2 * (π:ℂ) := by
  have e : (fun t => Faber.pull (S.strip i) B (hline (1/2) t)) =
      fun t => -preSchwarz (S.strip i) (hline (1/2) t) := by
    funext t
    have h := (S.turn i).ordered.field_top S.cover S.domain (hline_im (1/2) t)
    change Faber.pull (S.strip i) (field S.proj) (hline (1/2) t) = _ at h
    rw [Faber.pull,a]
    exact h
  rw [e,intervalIntegral.integral_neg]
  have h := (S.turn i).integral_speed S.cover S.domain (S.collars.port i) (S.endLift i)
    (s := 1/2) (by constructor <;> norm_num)
  change (∫ t in (0:ℝ)..S.width i, preSchwarz (S.strip i) (hline (1/2) t)) =
    turnRate at h
  rw [h,turnRate]
  linear_combination 2 * (π:ℂ) * Complex.I_mul_I

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
