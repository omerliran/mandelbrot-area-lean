module

public import MandelbrotArea.StripCollarFace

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
# The normalized cylinder embeds at sufficiently small height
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

public theorem Circuit.adjust_closed (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u)
    (i : y ∈ band ε ∪ axis) (n : ℤ) :
    adjust L₀ R₀ u (y + (n:ℂ)) = adjust L₀ R₀ u y + (n:ℂ) * (stride k:ℂ) := by
  rcases i with i|i
  · exact d.int_upper a i n
  exact d.int_base i n

public theorem Circuit.identify (d : Circuit P u ε L₀ R₀ k g) (p₀ : Projection U P)
    (a : EndLift P C ε u) (c₀ : Port U C R ε)
    (i : x ∈ adjust L₀ R₀ u '' (band ε ∪ axis))
    (j : y ∈ adjust L₀ R₀ u '' (band ε ∪ axis)) :
    projectStrip P L₀ R₀ x = projectStrip P L₀ R₀ y ↔
      ∃ n : ℤ, x = y + (n:ℂ) * (stride k:ℂ) := by
  have v : MapsTo wind (band ε ∪ axis) (ball (0:ℂ) R) := by
    rintro z (q|q)
    · exact c₀.wind_mem q
    exact mem_ball_zero_iff.mpr ((wind_unit q).trans_lt c₀.large)
  obtain ⟨t₀,j,rfl⟩ := j
  constructor
  · obtain ⟨s₀,i,rfl⟩ := i
    rw [d.project_closed p₀ a c₀ i,d.project_closed p₀ a c₀ j]
    intro e
    obtain ⟨n,rfl⟩ := (wind_eq s₀ t₀).mp (c₀.inj (v i) (v j) e)
    exact ⟨n,d.adjust_closed a.toBank j n⟩
  rintro ⟨n,rfl⟩
  have t : t₀ + (n:ℂ) ∈ band ε ∪ axis := by
    rcases j with m|m
    · exact .inl (band_add m n)
    exact .inr (by simpa [axis] using m)
  rw [← d.adjust_closed a.toBank j n,d.project_closed p₀ a c₀ t,
    d.project_closed p₀ a c₀ j,wind_add]

/-- Near the chosen end the physical projection identifies exactly
integer translates, including on the lower boundary. -/
public theorem Circuit.cylinder (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (a : EndLift P C ε u) (c₀ : Port U C R ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ x ∈ band η ∪ axis, ∀ y ∈ band η ∪ axis,
    projectStrip P L₀ R₀ x = projectStrip P L₀ R₀ y ↔
      ∃ n : ℤ, x = y + (n:ℂ) * (stride k:ℂ) := by
  obtain ⟨t,h,m,s₀⟩ := d.fills a.toBank a.pos le_rfl
  have b₀ : band t ∪ axis ⊆ adjust L₀ R₀ u '' (band ε ∪ axis) := by
    rw [image_union,d.base_image]
    exact union_subset_union s₀ Subset.rfl
  exact ⟨t,h,m,fun _ i _ j => d.identify p₀ a c₀ (b₀ i) (b₀ j)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
