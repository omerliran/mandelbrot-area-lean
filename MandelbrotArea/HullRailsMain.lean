module

public import MandelbrotArea.HullRailsRoof
public import MandelbrotArea.HullRailsTrace
public import MandelbrotArea.HullRailsSeparate
public import MandelbrotArea.HullRailsBase
public import MandelbrotArea.HullRailsPrior
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A single compact trace for all the intervening leaves
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {a b r s t u v : ℝ} {U K B W D Y : Set ℂ} {x y z : ℂ}
  {F G P : ℂ → ℂ} {n : ℕ} {T M Z : Set ℂ}

/-- The same compact trace works for all middle leaves, including
leaves with different later itineraries. The only terminal information
needed for entry is avoidance of the specified roof component. -/
public structure Encloses (E : Passage S) (G F : ℂ → ℂ) (J : Set ℝ)
    (T K : Set ℂ) (a b u v : ℝ) : Prop where
  compact : IsCompact K
  inside : K ⊆ disk
  rails : E.rails G a b u v ⊆ K
  bottom : E.foot G '' Icc a b ⊆ K
  covered : K ⊆ (E.shortRails G a b u v ∪ T) ∪ E.foot G '' Icc a b
  enters : ∀ s ∈ J, s ∈ Ioo a b → ∀ t ∈ Ioc (0:ℝ) 1,
    Disjoint (E.rise G s '' Icc 0 t) T →
    (∀ᶠ z in 𝓝 (E.foot G s), z ∈ addedRegion K → z ∈ F ⁻¹' S.region) →
    E.rise G s '' Ioc 0 t ⊆ addedRegion K

public theorem Flanks.encloses (h : Flanks E G J T a b u v)
    (d : Recovered x n P (E.physical J) G F)
    (q : Projection U P) (o : IsOpen U) (j : IsOpen J)
    (m : J ⊆ E.baseInterval) (i : T ⊆ disk) :
    ∃ K, Encloses E G F J T K a b u v := by
  obtain ⟨W,e,k,c,l,r⟩ := h.join
  obtain ⟨k₁,c₁⟩ := h.trace d m k c l r
  have b₀ := h.base m
  have a₀ := h.ends
  have r₁ := h.in_disk d m
  refine ⟨E.joinTrace G (E.rails G a b u v ∪ W) a b,
    k₁.union (isCompact_Icc.image_of_continuousOn (d.foot_cont.mono b₀)),
    union_subset (union_subset r₁ (e.trans i)) (d.foot_into.mono_left b₀).image_subset,
    subset_union_left.trans subset_union_left,subset_union_right,
    union_subset_union (union_subset h.cover (e.trans subset_union_right)) Subset.rfl,?_⟩
  intro s y w t p f g
  have z₀ : (0:ℝ) ∈ Icc 0 t := left_mem_Icc.mpr p.1.le
  have z₁ : Icc (0:ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right p.2
  have v₁ := (h.misses_middle d m y w).mono_left (image_mono z₁)
  have v₂ := disjoint_union_right.mpr ⟨v₁,f.mono_right e⟩
  have v₃ := d.rise_off_foot m y
  exact d.enter_trace q o j m y b₀ w k₁ c₁ (.inl a₀.1) (.inl a₀.2)
    (disjoint_left.mp v₂ ⟨0,z₀,rfl⟩) g p
    (disjoint_union_right.mpr ⟨v₂.mono_left (image_mono Ioc_subset_Icc_self),
      v₃.mono (image_mono (Ioc_subset_Ioc_right p.2)) (image_mono b₀)⟩)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
