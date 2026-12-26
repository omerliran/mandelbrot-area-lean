module

public import MandelbrotArea.ShoreChartSegment
public import MandelbrotArea.ShoreChartFixed

/-!
# A deck map preserving an arc fixes both endpoints after squaring
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {b x : ℂ} {l r ε : ℝ} {P g u : ℂ → ℂ}

public theorem ClosedDeck.fix_pair (d : ClosedDeck P g) (k : Bank ε u)
    (p : Segment b (shore u) l r) (e : g '' shore u = shore u)
    (i : x ∈ closure (shore u) \ shore u) : g (g x) = x := by
  have inj : InjOn g (closure (shore u)) :=
    d.closed.injOn.mono (k.closure_bound.trans sphere_subset_closedBall)
  have perm : g '' (closure (shore u) \ shore u) = closure (shore u) \ shore u := by
    rw [inj.image_sdiff_subset subset_closure, d.shore_closure k, e]
  rw [p.ends, image_pair, pair_eq_pair_iff] at perm
  rw [p.ends, mem_insert_iff, mem_singleton_iff] at i
  rcases perm with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases i with rfl | rfl
  · rw [hl, hl]
  · rw [hr, hr]
  · rw [hl, hr]
  · rw [hr, hl]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
