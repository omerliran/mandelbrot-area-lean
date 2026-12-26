module

public import MandelbrotArea.CoreCutoffRamp
public import MandelbrotArea.CoreCutoffScalar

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
# The real contribution of the transition is nonnegative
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

public theorem ramp_slope (a : DifferentiableAt ℝ H₀ z) (s : ℝ) :
    slope (fun t => Real.smoothTransition (H₀ t - s)) z =
      deriv Real.smoothTransition (H₀ z - s) • slope H₀ z := by
  apply slope_eq
  intro w
  rw [ramp_apply a s w,smul_mul_assoc,Complex.smul_re,smul_eq_mul]

/-- Raising the cutoff with the density gives a nonnegative gradient
term in addition to the density squared. -/
public theorem Projection.weighted_bar (p₀ : Projection U P) (o : IsOpen U)
    (s : ℝ) (i : z ∈ U) :
    (Faber.bar (weighted P s) z).re =
      Real.smoothTransition (logDensity P z - s) * density P z ^ 2 +
      deriv Real.smoothTransition (logDensity P z - s) * ‖field P z‖ ^ 2 := by
  have a := (p₀.smooth_log o i).differentiableAt (by norm_num)
  have b := (p₀.smooth_field o i).differentiableAt one_ne_zero
  unfold weighted
  rw [bar_smul (ramp_diff a s) b,p₀.bar_field o i,ramp_slope a s]
  change (_ + conj (_ • field P z) * field P z : ℂ).re = _
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal]
  rw [mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.add_re,← Complex.ofReal_mul,Complex.ofReal_re,← Complex.ofReal_mul,Complex.ofReal_re]

public theorem CutField.real_nonneg {S : Layout Idx} (h : CutField S T s B₀) (j : z ∈ S.core) :
    0 ≤ (Faber.bar B₀ z).re := by
  have e : Faber.bar B₀ z = Faber.bar (weighted S.proj s) z := by
    rw [Faber.bar,Faber.bar,(h.core z j).fderiv_eq]
  rw [e,S.cover.weighted_bar S.domain s j.1]
  exact add_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _))
    (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (sq_nonneg _))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
