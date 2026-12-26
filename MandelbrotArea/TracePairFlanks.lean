module

public import MandelbrotArea.TracePairBasic

/-!
# Accounting for the starting island and the two flanks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {K T Y : Set ℂ} {x : ℂ} {n : ℕ} {u v α β : ℝ}

public theorem Flanks.repel (f : Flanks E G J T α β u v)
    (c : Recovered x n P (E.physical J) G F) (m : J ⊆ E.baseInterval)
    (l : MapsTo (E.foot G) E.baseInterval Y) (k : IsClosed K)
    (a : Disjoint (E.shortRails G α β u v) K) (b₀ : Disjoint Y (Envelope.solid K)) :
    Disjoint (E.shortRails G α β u v) (Envelope.solid K) :=
  f.before c m k a (disjoint_left.mp b₀ (l (m f.left))) (disjoint_left.mp b₀ (l (m f.right)))

public theorem Encloses.account (d : Encloses E G F J T K α β u v)
    (l : MapsTo (E.foot G) (Icc α β) Y) : K ⊆ (E.shortRails G α β u v ∪ T) ∪ Y :=
  d.covered.trans (union_subset_union Subset.rfl l.image_subset)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
