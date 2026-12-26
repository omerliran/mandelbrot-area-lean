module

public import MandelbrotArea.MetricFieldTop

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
# Clockwise winding in the logarithmic strip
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

/-- Logarithm of a nonvanishing function on a connected region. -/
public structure LogOf (V : Set ℂ) (f L : ℂ → ℂ) : Prop where
  cont : ContinuousOn L V
  value : ∀ z ∈ V, Complex.exp (L z) = f z

/-- The physical circle is traversed once clockwise. -/
@[expose] public def turnRate : ℂ := -(2 * π * Complex.I)

public theorem turnRate_ne : turnRate ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

public theorem deriv_wind (z : ℂ) : deriv wind z = wind z * turnRate := by
  have h := ((hasDerivAt_id' z).const_mul turnRate).cexp
  exact h.deriv.trans (by rw [mul_one]; rfl)

/-- A horizontal coordinate on the complex strip. -/
@[expose] public def hline (s : ℝ) (t : ℝ) : ℂ := (t:ℂ) + (s:ℂ)*Complex.I

@[simp] public theorem hline_re (s t : ℝ) : (hline s t).re = t := by simp [hline]
@[simp] public theorem hline_im (s t : ℝ) : (hline s t).im = s := by simp [hline]

public theorem hline_in (i : s ∈ Ioo 0 ε) (t : ℝ) : hline s t ∈ band ε := by
  change (hline s t).im ∈ Ioo 0 ε
  rwa [hline_im]

public theorem hline_cont (s : ℝ) : Continuous (hline s) :=
  Complex.continuous_ofReal.add continuous_const

public theorem hline_end (s : ℝ) : hline s 1 = hline s 0 + 1 := by
  simp [hline,add_comm]

public theorem Circuit.adjust_in (d : Circuit P u ε L₀ R₀ k g)
    (h : Bank ε u) : MapsTo (adjust L₀ R₀ u) (band ε) (band 1) :=
  d.ordered.to_band.comp h.inside

public theorem Circuit.adjust_reg (d : Circuit P u ε L₀ R₀ k g)
    (h : EndLift P C ε u) : AnalyticOnNhd ℂ (adjust L₀ R₀ u) (band ε) :=
  d.ordered.channel_reg.comp h.analytic h.inside

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
