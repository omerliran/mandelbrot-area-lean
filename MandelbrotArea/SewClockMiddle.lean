module

public import MandelbrotArea.SewClockBasic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Affine
import Mathlib.Tactic.FunProp

/-!
# Splitting a closed segment of the leaf at an unmarked time
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M : Set ℂ} {L : ℝ → ℂ} {α β τ : ℝ}

/-- Interpolate the clocks in the original parameter interval, allowing
either or both of the two subintervals to be singletons. -/
public theorem leafArc_split (c : ContinuousOn L (Icc 0 1)) (l : 0 ≤ α)
    (p : α ≤ τ) (q : τ ≤ β) (r : β ≤ 1) (e : ∀ s ∈ Icc α β, L s ∉ M)
    (m : leafArc c l p (q.trans r) 1 = leafArc c (l.trans p) q r 0) :
    Same M (leafArc c l (p.trans q) r)
      (splice (leafArc c l p (q.trans r)) (leafArc c (l.trans p) q r) m) := by
  let clock (a b : ℝ) : Path a b :=
    ⟨⟨leafTime a b, by unfold leafTime; fun_prop⟩, leafTime_zero a b, leafTime_one a b⟩
  let cut := (clock α τ).trans (clock τ β)
  have inside (t : I) : cut t ∈ Icc α β := by
    have ht : cut t ∈ range cut := mem_range_self t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u, h⟩ | ⟨u, h⟩
    · rw [← h]
      exact Icc_subset_Icc le_rfl q (leafTime_closed p u)
    · rw [← h]
      exact Icc_subset_Icc p le_rfl (leafTime_closed q u)
  let T (z : I × I) := AffineMap.lineMap (clock α β z.2) (cut z.2) z.1.val
  have ct : Continuous T :=
    ((clock α β).continuous.comp continuous_snd).lineMap
      (cut.continuous.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)
  have rangeT (z : I × I) : T z ∈ Icc α β :=
    (convex_Icc α β).lineMap_mem (leafTime_closed (p.trans q) z.2)
      (inside z.2) z.1.property
  refine same_square (L ∘ T) (c.comp_continuous ct
    (fun z => Icc_subset_Icc l r (rangeT z))) ?_ ?_ ?_ ?_ (fun z _ _ => e _ (rangeT z))
  · intro t
    change L (T (0, t)) = L (clock α β t)
    simp [T]
  · intro t
    rw [comp_apply, show T (1, t) = cut t by simp [T]]
    simp only [cut, splice, Path.coe_toContinuousMap, Path.trans_apply]
    split <;> rfl
  · intro t
    change L (T (t, 0)) = L (clock α β 0)
    simp [T]
  · intro t
    change L (T (t, 1)) = L (clock α β 1)
    simp [T]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
