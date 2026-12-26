module

public import MandelbrotArea.MetricFieldSmooth
public import MandelbrotArea.MetricFieldMiddle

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
# The pulled-back field on the middle line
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

/-- At a stationary point of the pulled-back density the derivative
of the field is not needed. The field itself cancels the logarithmic
derivative of the chart speed. -/
public theorem pull_neg (a : AnalyticAt ℂ f z) (q : deriv f z ≠ 0)
    (e : DifferentiableAt ℝ H₀ (f z))
    (h : HasFDerivAt (fun w => H₀ (f w) + Real.log ‖deriv f w‖)
      (0 : ℂ →L[ℝ] ℝ) z) :
    Faber.pull f (slope H₀) z = -preSchwarz f z := by
  have b := e.hasFDerivAt.comp z (a.differentiableAt.restrictScalars ℝ).hasFDerivAt
  have t := (b.fun_add (log_norm_diff a.deriv q).hasFDerivAt).unique h
  apply eq_neg_iff_add_eq_zero.mpr
  have u : slope (fun _ : ℂ => (0:ℝ)) z =
      Faber.pull f (slope H₀) z + preSchwarz f z := by
    apply slope_eq
    intro w
    have l := congrArg (fun k : ℂ →L[ℝ] ℝ => k w) t
    simp only [add_apply,ContinuousLinearMap.comp_apply,Faber.real_deriv a.differentiableAt,
      log_norm_apply a.deriv q,zero_apply] at l
    rw [slope_apply H₀] at l
    rw [(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) z).fderiv,zero_apply]
    rw [Faber.pull,preSchwarz,add_mul,Complex.add_re,← l]
    congr 2
    ring
  rw [← u,slope,(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) z).fderiv]
  simp

public theorem Ends.field_top (d : Ends L₀ R₀) (p₀ : Projection U P) (o : IsOpen U)
    (i : z.im = 1/2) :
    Faber.pull (projectStrip P L₀ R₀) (field P) z = -preSchwarz (projectStrip P L₀ R₀) z := by
  have j : z ∈ band 1 := ⟨i.symm ▸ half_pos zero_lt_one,i.symm ▸ half_lt_self zero_lt_one⟩
  have l : projectStrip P L₀ R₀ z ∈ U := by
    rw [d.project p₀ j]
    exact p₀.into (d.to_disk j)
  exact pull_neg (d.project_reg p₀ _ j) (d.strip_ne p₀ o j)
    ((p₀.smooth_log o l).differentiableAt (by norm_num)) (d.middle_zero p₀ o i)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
