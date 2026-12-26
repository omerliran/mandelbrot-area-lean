module

public import MandelbrotArea.StripFluxDiff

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

/-!
# A planar divergence formula on a closed strip rectangle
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

/-- The divergence theorem for a rectangle in a single open strip. -/
public theorem tile_divergence (hp : 0 ≤ p) (hs : 0 < s) (l : s ≤ 1/2)
    (a : ∀ z ∈ band 1, ContDiffAt ℝ 1 G z) :
    (∫ t in tile p s, Faber.bar G (xy t)) =
      (((∫ t in (0:ℝ)..p, Complex.I * G (hline (1/2) t)) -
         ∫ t in (0:ℝ)..p, Complex.I * G (hline s t)) +
         ∫ y in s..(1/2:ℝ), G (hline y p)) -
         ∫ y in s..(1/2:ℝ), G (hline y 0) := by
  let f := G ∘ xy
  let g : ℝ × ℝ → ℂ := fun t => Complex.I * G (xy t)
  have d t (m : t ∈ tile p s) := a _ (xy_in hs m)
  have b t (m : t ∈ tile p s) := xy_flux t ((d t m).differentiableAt one_ne_zero)
  have c : ContinuousOn (fun t => Faber.bar G (xy t)) (tile p s) := by
    have j : Continuous xy := xy_eq.symm ▸ Complex.equivRealProdCLM.symm.continuous
    intro t m
    exact ((Faber.bar_cont (d t m)).comp j.continuousAt).continuousWithinAt
  have e : EqOn (fun t => fderiv ℝ f t (1,0) + fderiv ℝ g t (0,1))
      (fun t => Faber.bar G (xy t)) (tile p s) :=
    fun t m => xy_div t ((d t m).differentiableAt one_ne_zero)
  have sub : Ioo (0:ℝ) p ×ˢ Ioo s (1/2) ⊆ tile p s := fun _ m =>
    ⟨⟨m.1.1.le,m.2.1.le⟩,⟨m.1.2.le,m.2.2.le⟩⟩
  rw [← setIntegral_congr_fun (show MeasurableSet (tile p s) from measurableSet_Icc) e]
  exact integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g)
    (0,s) (p,1/2) ⟨hp,l⟩
    (fun t m => (b t m).1.continuousAt.continuousWithinAt)
    (fun t m => (b t m).2.continuousAt.continuousWithinAt)
    (fun t m => (b t (sub m)).1.hasFDerivAt)
    (fun t m => (b t (sub m)).2.hasFDerivAt) (c.congr e).integrableOn_Icc

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
