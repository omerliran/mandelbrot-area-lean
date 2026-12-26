module

public import MandelbrotArea.RailSelectionRow
public import MandelbrotArea.RailSelectionAvoid
public import MandelbrotArea.RailSelectionImage
public import MandelbrotArea.RailSelectionLane
public import MandelbrotArea.RailSelectionEnds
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
# From collision area to disjoint flanks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {U V W J K T : Set ℝ} {a b x y s r t : ℝ} {h : ℕ}
  {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {G P : ℂ → ℂ} {Y Z : Set ℂ}
  {U' W' K' : Set ℝ} {R : Set (ℝ × ℝ)}
  {F H : ℂ → ℂ} {z w : ℂ}

/-- Choose two bases for each map. Any rail of one pair avoids both
rails of the other pair throughout open time. Neither of the two
sets of possible bases needs to be measurable. -/
public theorem select_rails (j : U ⊆ J) (k : W ⊆ T) (m : volume J ≠ ⊤)
    (n : volume T ≠ ⊤) (o : IsOpen J) (p : IsOpen T)
    (q : s ∈ bufferedBase U) (d : t ∈ bufferedBase W)
    (e : ∀ K ⊆ J, ∀ K' ⊆ T, IsOpen K → IsOpen K' →
      volume.real K ≤ 24 → volume.real K' ≤ 24 → volume (crossPairs F H K K') ≤ 48) :
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ W, ∃ d ∈ W, s ∈ Ioo a b ∧ t ∈ Ioo c d ∧
      Disjoint (openRail F a ∪ openRail F b) (openRail H c ∪ openRail H d) := by
  obtain ⟨L,l,M,g,l₀,g₀,l₁,g₁,K,v,i,l₂,g₂,v₀⟩ := buffered_sides o m j q
  obtain ⟨L',l',M',g',l₀',g₀',l₁',g₁',K',v',i',l₂',g₂',v₀'⟩ := buffered_sides p n k d
  have z₀ := e K v K' v' i i' v₀ v₀'
  obtain ⟨a,u,u₀⟩ := light_row z₀ l₁
  obtain ⟨b,w,w₀⟩ := light_row z₀ g₁
  obtain ⟨c,y,p₁,p₂⟩ := avoid_pair u₀ w₀ l₁'
  obtain ⟨d',x,q₁,q₂⟩ := avoid_pair u₀ w₀ g₁'
  refine ⟨a,l u,b,g w,c,l' y,d',g' x,⟨l₀ u,g₀ w⟩,⟨l₀' y,g₀' x⟩,?_⟩
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨crossPairs_miss (l₂ u) (l₂' y) p₁,
      crossPairs_miss (l₂ u) (g₂' x) q₁⟩,
      disjoint_union_right.mpr ⟨crossPairs_miss (g₂ w) (l₂' y) p₂,
      crossPairs_miss (g₂ w) (g₂' x) q₂⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
