module

public import MandelbrotArea.IslandLocalBasic

/-!
# Hull containment and connected subsets of the filled region
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {K Y : Set ℂ} {a : ℂ}

public theorem solid_in_disk (k : IsCompact K) (s : K ⊆ disk) :
    Envelope.solid K ⊆ disk := by
  obtain ⟨z,i,m⟩ := (k.insert 0).exists_isMaxOn (insert_nonempty _ _) continuous_norm.continuousOn
  have r := mem_ball_zero_iff.mp (insert_subset center_disk s i)
  intro w h
  exact mem_ball_zero_iff.mpr (lt_of_le_of_lt
    (h id differentiable_id _ (norm_nonneg z) (fun _ j => m (mem_insert_of_mem _ j))) r)

public theorem inside_of_connected (k : IsClosed K) (c : IsPreconnected Y)
    (v : Disjoint Y K) (h : a ∈ Y) (n : a ∈ Envelope.solid K) :
    Y ⊆ addedRegion K := by
  intro z i
  refine ⟨?_,disjoint_left.mp v i⟩
  by_contra e
  exact disjoint_left.mp (outside_of_connected k c v i e) h n

end MandelbrotArea.Periods.Renorm.Coverage.Surface
