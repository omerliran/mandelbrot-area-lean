module

public import MandelbrotArea.StripWindingBalance
public import MandelbrotArea.StripWindingAxis
public import MandelbrotArea.StripWindingShift
public import MandelbrotArea.StripWindingStep
public import MandelbrotArea.StripWindingSpeed
public import MandelbrotArea.StripWindingLog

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
# A single clockwise turn of the projection derivative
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

/-- Read off the winding of the projection derivative from the one turn
of the physical chart. Only the logarithm of the adjusted lift's derivative
uses a principal branch, along a sufficiently low segment of length one. -/
public theorem Circuit.speed_increment (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (a : Port U C R ε) (h : EndLift P C ε u)
    (l : LogOf (band 1) (deriv (projectStrip P L₀ R₀)) Lₛ) (i : z ∈ band 1) :
    Lₛ (z + (stride k:ℂ)) - Lₛ z = turnRate := by
  obtain ⟨J,j⟩ := a.speed_log
  obtain ⟨s,t,sl⟩ := d.low_slit p₀ a h
  let D := adjust L₀ R₀ u
  let T := hline s '' Icc (0:ℝ) 1
  have conn : IsPreconnected T := isPreconnected_Icc.image (hline s) (hline_cont s).continuousOn
  have inside : MapsTo D (band ε) (band 1) := d.adjust_in h.toBank
  have c : ContinuousOn (balance Lₛ J D) T := by
    rintro _ ⟨x,m,rfl⟩
    have y := hline_in t x
    exact (balance_cont l j (sl x m) (d.adjust_reg h _ y) (inside y)
      (a.wind_mem y)).continuousWithinAt
  have b : ∀ w ∈ T, Complex.exp (balance Lₛ J D w) = 1 := by
    rintro _ ⟨x,m,rfl⟩
    have y := hline_in t x
    exact balance_unit (l.value _ (inside y)) (j.value _ (a.wind_mem y))
      (sl x m) (d.speed p₀ a h y)
  have one : hline s 1 ∈ T := mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one)
  have zero : hline s 0 ∈ T := mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)
  have e := constant_log conn c b one zero
  rw [hline_end] at e
  have m := hline_in t 0
  rw [l.increment (fun _ j => d.strip_step p₀ j) i (inside m)]
  exact balance_change _ (d.upper_step h.toBank m) (d.adjust_step h m) e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
