module

public import MandelbrotArea.StripCollarRim
public import MandelbrotArea.StripCollarMain
public import MandelbrotArea.StripCollarTranslate
public import MandelbrotArea.StripCollarWind
public import MandelbrotArea.StripCollarOpen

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

/-!
# Projection of a normalized strip to the whole exterior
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

/-- The physical projection in normalized strip coordinates, defined on
the lower line by the inside limit. -/
@[expose] public def projectStrip (P : ℂ → ℂ) (L R : ℂ) :=
  rimValue P ∘ unchannel L R

public theorem Ends.project (d : Ends L₀ R₀) (p₀ : Projection U P)
    (i : z ∈ band 1) : projectStrip P L₀ R₀ z = P (unchannel L₀ R₀ z) :=
  p₀.rim (d.to_disk i)

public theorem Ends.project_reg (d : Ends L₀ R₀) (p₀ : Projection U P) :
    AnalyticOnNhd ℂ (projectStrip P L₀ R₀) (band 1) := by
  intro z i
  apply ((p₀.analytic _ (d.to_disk i)).comp (d.unchannel_reg z i)).congr
  filter_upwards [(band_open 1).mem_nhds i] with w j
  exact (d.project p₀ j).symm

public theorem Circuit.project_step (d : Circuit P u ε L₀ R₀ k g) (p₀ : Projection U P)
    (i : z ∈ band 1) :
    projectStrip P L₀ R₀ (z + (stride k:ℂ)) = projectStrip P L₀ R₀ z := by
  have a := d.ordered.to_disk i
  have j := d.deck.map.bij.mapsTo a
  have m := d.channel_step (.inl a)
  rw [d.ordered.inverse.2 i] at m
  rw [d.ordered.project p₀ ((band_shift _ _ _).mpr i),d.ordered.project p₀ i,
    ← m,d.ordered.inverse.1 j,d.deck.over _ a]

public theorem Circuit.project_adjust (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (l₀ : EndLift P C ε u) (i : z ∈ band ε) :
    projectStrip P L₀ R₀ (adjust L₀ R₀ u z) = C (wind z) := by
  have a := l₀.inside i
  rw [adjust,comp_apply,d.ordered.project p₀ (d.ordered.to_band a),
    d.ordered.inverse.1 a,l₀.over _ i,comp_apply]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
