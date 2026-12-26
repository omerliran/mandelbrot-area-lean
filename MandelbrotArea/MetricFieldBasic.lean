module

public import MandelbrotArea.CoverMetricLocal
public import MandelbrotArea.CoverMetricStrip
public import MandelbrotArea.CoverMetricTest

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
# The differential of the logarithmic density and local formulas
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

/-- The complex coefficient representing a real differential
by taking the real part after multiplication. -/
@[expose] public def slope (H : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ H z 1 : ℂ) - Complex.I * (fderiv ℝ H z Complex.I : ℂ)

/-- Logarithm of the plane density. -/
@[expose] public def logDensity (P : ℂ → ℂ) (z : ℂ) : ℝ := Real.log (density P z)

/-- Differential of log density, as the coefficient of a complex one-form. -/
@[expose] public def field (P : ℂ → ℂ) := slope (logDensity P)

/-- Logarithmic derivative of a chart derivative. -/
@[expose] public def preSchwarz (v : ℂ → ℂ) (z : ℂ) := deriv (deriv v) z / deriv v z

/-- The nonholomorphic part of the field in disk coordinates. -/
@[expose] public def correction (v : ℂ → ℂ) (z : ℂ) :=
  2 * Faber.form v v z / (1 - (‖v z‖^2 : ℝ) : ℂ)

/-- Log density in a disk coordinate, written as the sum of a
constant, the chart speed and a potential on the disk. -/
@[expose] public def chartLog (v : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log 2 + Real.log ‖deriv v z‖ - Real.log (1 - ‖v z‖^2)

public theorem slope_eq (e : ∀ w : ℂ, fderiv ℝ H₀ z w = (A₀*w).re) :
    slope H₀ z = A₀ := by
  rw [slope,e,e]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

public theorem slope_apply (H : ℂ → ℝ) (z w : ℂ) :
    fderiv ℝ H z w = (slope H z * w).re := by
  have m : w = w.re • (1:ℂ) + w.im • Complex.I := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  conv_lhs => rw [m,map_add,map_smul,map_smul]
  simp only [slope,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
