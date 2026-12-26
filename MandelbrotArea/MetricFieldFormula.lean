module

public import MandelbrotArea.MetricFieldPotential
public import MandelbrotArea.MetricFieldSpeed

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
# The complex coefficient of the log density differential in a local chart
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

/-- Compute the differential of the logarithm in any disk coordinate. -/
public theorem slope_chartLog (a : AnalyticAt ℂ v z) (i : v z ∈ disk) (q : deriv v z ≠ 0) :
    slope (chartLog v) z = preSchwarz v z + correction v z := by
  have b := log_norm_diff a.deriv q
  have c := gap_diff a i
  apply slope_eq
  intro w
  unfold chartLog
  rw [fderiv_fun_sub (b.const_add _) c,fderiv_const_add]
  simp only [sub_apply,log_norm_apply a.deriv q,gap_apply a i,
    neg_mul,Complex.neg_re,sub_neg_eq_add,add_mul,Complex.add_re,preSchwarz]

/-- Equality in a neighborhood gives the field formula in a neighborhood. -/
public theorem field_chart (a : AnalyticAt ℂ v z) (e : v z = 0) (q : deriv v z ≠ 0)
    (l : logDensity P =ᶠ[𝓝 z] chartLog v) :
    field P =ᶠ[𝓝 z] fun w => preSchwarz v w + correction v w := by
  have r := open_disk.mem_nhds (show v z ∈ disk by rw [e]; exact center_disk)
  have n := a.deriv.continuousAt.eventually_ne q
  filter_upwards [a.eventually_analyticAt,a.continuousAt r,n,l.fderiv (𝕜 := ℝ)] with w b m k h
  change slope (logDensity P) w = _
  rw [← slope_chartLog b m k,slope,slope,h]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
