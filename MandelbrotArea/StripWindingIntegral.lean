module

public import MandelbrotArea.StripWindingJump
public import MandelbrotArea.StripWindingDeriv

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
# The logarithmic derivative over one horizontal period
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

/-- Integrate the logarithmic derivative along a horizontal segment. -/
public theorem LogOf.integral (l : LogOf (band 1) (deriv f) Lₛ)
    (a : AnalyticOnNhd ℂ f (band 1)) (i : s ∈ Ioo 0 1) (r : ℝ) :
    (∫ t in (0:ℝ)..r, preSchwarz f (hline s t)) =
      Lₛ (hline s r) - Lₛ (hline s 0) := by
  have b (t : ℝ) : deriv Lₛ (hline s t) = preSchwarz f (hline s t) :=
    l.deriv_eq (band_open _) (a _ (hline_in i t)).deriv (hline_in i t)
  have c (t : ℝ) : AnalyticAt ℂ Lₛ (hline s t) :=
    l.reg (band_open _) (a _ (hline_in i t)).deriv (hline_in i t)
  have e (t : ℝ) (_ : t ∈ uIcc 0 r) :
      HasDerivAt (fun x => Lₛ (hline s x)) (preSchwarz f (hline s t)) t := by
    have k := (c t).differentiableAt.hasDerivAt.comp (t:ℂ)
      ((hasDerivAt_id' (t:ℂ)).add_const ((s:ℂ)*Complex.I))
    rw [mul_one,b] at k
    exact k.comp_ofReal
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt e
  apply Continuous.intervalIntegrable
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((c t).deriv.continuousAt.comp (hline_cont s).continuousAt).congr
    (Eventually.of_forall b)

public theorem Circuit.integral_speed (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (o : IsOpen U) (a : Port U C R ε) (h : EndLift P C ε u)
    (i : s ∈ Ioo 0 1) :
    (∫ t in (0:ℝ)..stride k, preSchwarz (projectStrip P L₀ R₀) (hline s t)) =
      turnRate := by
  obtain ⟨L,l⟩ := d.ordered.speed_log p₀ o
  have e : hline s (stride k) = hline s 0 + (stride k:ℂ) := by simp [hline,add_comm]
  rw [l.integral (d.ordered.project_reg p₀) i,e,d.speed_increment p₀ a h l (hline_in i 0)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
