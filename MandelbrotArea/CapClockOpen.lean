module

public import MandelbrotArea.CapClockInner

/-!
# Cutting a marked path into two caps and an open middle
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {τ : C(I,ℂ)} {a b : I}

public theorem cap_join_parts (m : ∀ t, t ≠ 0 → t ≠ 1 → τ t ∉ M)
    (p : a ∈ Ioo (0:I) 1) (q : b ∈ Ioo (0:I) 1)
    (l : ∀ t ≤ a, τ t ∈ U) (r : ∀ t ≥ b, τ t ∈ V) :
    CapJoin M U V (τ 0) (τ 1) (pathPart τ 0 a) (pathPart τ a b) (pathPart τ 1 b) := by
  have miss {t : I} (h : t ∈ Ioo (0:I) 1) : τ t ∉ M := m t h.1.ne' h.2.ne
  have last (t : I) : b ≤ timePart 1 b t := by
    change AffineMap.lineMap (1:ℝ) b.val t.val ∈ Ici b.val
    exact (convex_Ici b.val).lineMap_mem b.property.2 le_rfl t.property
  exact ⟨⟨pathPart_zero τ 0 a,fun t => l _ (timePart_mem p.1.le t).2,
    fun _ h => miss (timePart_left p.1 p.2 h)⟩,
    ⟨pathPart_zero τ 1 b,fun t => r _ (last t),fun _ h => miss (timePart_right q.1 q.2 h)⟩,
    (pathPart_one τ 0 a).trans (pathPart_zero τ a b).symm,
    (pathPart_one τ 1 b).trans (pathPart_one τ a b).symm,fun t => miss (timePart_mid p q t)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
