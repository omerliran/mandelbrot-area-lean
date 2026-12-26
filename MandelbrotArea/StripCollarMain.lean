module

public import MandelbrotArea.StripCollarShift
public import MandelbrotArea.StripCollarCompact
public import MandelbrotArea.StripCollarPre
public import MandelbrotArea.StripCollarPost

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
# Comparing all thin collars in both directions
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

/-- Periodicity turns pointwise upper-side containment into a uniform band. -/
public theorem Repeats.uniform (a : Repeats p V) (h : 0 < p)
    (q : ∀ x ∈ axis, ∀ᶠ z in 𝓝 x, 0 < z.im → z ∈ V) :
    ∃ η : ℝ, 0 < η ∧ band η ⊆ V := by
  obtain ⟨η,i,f⟩ := compact_base q p
  refine ⟨η,i,?_⟩
  intro z j
  obtain ⟨n,t,u,e⟩ := reduce_point h z
  apply (a.int z n).mpr
  rw [e]
  exact f t u _ j

/-- All sufficiently low points from the physical collar land in the
prescribed open band of the height-one chart. -/
public theorem Circuit.thin (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u)
    (j : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ MapsTo (adjust L₀ R₀ u) (band η) (band δ) := by
  obtain ⟨t,h,b₀⟩ := (d.pre_repeats a δ).uniform one_pos (d.pre_local a j)
  exact ⟨min t ε,lt_min h a.pos,min_le_right _ _,fun _ i =>
    (b₀ (band_thin (min_le_left _ _) i)).2⟩

/-- Conversely the image of every such collar contains a whole open
band above the base line, with no restriction on its real coordinate. -/
public theorem Circuit.fills (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u)
    (j : 0 < δ) (h : δ ≤ ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ band η ⊆ adjust L₀ R₀ u '' band δ := by
  obtain ⟨t,i,b₀⟩ := (d.post_repeats a h).uniform (d.positive a) (d.post_local a j)
  exact ⟨min t 1,lt_min i one_pos,min_le_right _ _,(band_thin (min_le_left _ _)).trans b₀⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
