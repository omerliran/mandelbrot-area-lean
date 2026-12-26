module

public import MandelbrotArea.CapJoinBasic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Affine

/-!
# Reparametrizing a path while keeping interior times unmarked
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M : Set ℂ} {γ η : C(I,ℂ)}

/-- Interpolation of the two clocks preserves the open time interval. -/
public theorem same_reparam (m : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) («σ» : C(I,I))
    (a : «σ» 0 = 0) (b : «σ» 1 = 1) (l : ∀ t, t ≠ 0 → «σ» t ≠ 0)
    (r : ∀ t, t ≠ 1 → «σ» t ≠ 1) (eq : ∀ t, η t = γ («σ» t)) :
    Same M γ η := by
  let T (q : I × I) : I :=
    ⟨AffineMap.lineMap q.2.val («σ» q.2).val q.1.val,
      (convex_Icc (0:ℝ) 1).lineMap_mem q.2.property («σ» q.2).property q.1.property⟩
  have c : Continuous T := by
    unfold T
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).lineMap
      (continuous_subtype_val.comp («σ».continuous.comp continuous_snd))
      (continuous_subtype_val.comp continuous_fst)) _
  refine same_square (γ ∘ T) (γ.continuous.comp c) ?_ ?_ ?_ ?_ ?_
  · intro t
    exact congrArg γ (Subtype.ext (by simp [T]))
  · intro t
    rw [eq]
    exact congrArg γ (Subtype.ext (by simp [T]))
  · intro t
    exact congrArg γ (Subtype.ext (by simp [T,a]))
  · intro t
    exact congrArg γ (Subtype.ext (by simp [T,b]))
  intro q u v
  have mid {s : I} (i : s ≠ 0) (j : s ≠ 1) : s.val ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne s.property.1 (unitInterval.coe_ne_zero.mpr i).symm,
      lt_of_le_of_ne s.property.2 (unitInterval.coe_ne_one.mpr j)⟩
  have h : (T q).val ∈ Ioo (0:ℝ) 1 :=
    (convex_Ioo (0:ℝ) 1).lineMap_mem (mid u v) (mid (l _ u) (r _ v)) q.1.property
  exact m (T q) (unitInterval.coe_ne_zero.mp h.1.ne') (unitInterval.coe_ne_one.mp h.2.ne)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
