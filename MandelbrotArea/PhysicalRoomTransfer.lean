module

public import MandelbrotArea.PhysicalRoomBasic
import MandelbrotArea.DiskSystemApart
import MandelbrotArea.WindowTransferPolynomial
import Mathlib.Analysis.Complex.Basic

/-!
# Physical bounds in normalized coordinates
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m j : ℕ} {E U V : Set ℂ} {x : ℂ} {R s : ℝ} {φ : ℂ → ℂ}

/-- Pull a physical collar back to the normalized source closure. -/
public lemma scale_collar (ne : dyn x m ≠ 0) (u : physical m x '' E = U)
    (g : closure U ⊆ (physical m x ∘ φ) '' ball 0 s) : closure E ⊆ φ '' ball 0 s := by
  have co : Continuous (physical m x) := continuous_id'.div_const _
  rw [← u] at g
  intro z hz
  obtain ⟨w, hw, e⟩ := g (image_closure_subset_closure_image co (mem_image_of_mem _ hz))
  exact ⟨w, hw, (div_left_inj' ne).mp e⟩

/-- A bound on the open physical image gives a weak bound on the normalized closure. -/
public lemma scale_bound (ne : dyn x m ≠ 0) (v : physical m x '' E = V)
    (p : V ⊆ ball (0:ℂ) R) (z : ℂ) (q : z ∈ closure E) : ‖z‖ ≤ R * ‖dyn x m‖ := by
  have co : Continuous (physical m x) := continuous_id'.div_const _
  rw [← v] at p
  have bound : physical m x z ∈ closedBall (0 : ℂ) R :=
    closure_minimal (p.trans ball_subset_closedBall) isClosed_closedBall
      (image_closure_subset_closure_image co (mem_image_of_mem _ q))
  rwa [mem_closedBall_zero_iff, physical, norm_div, div_le_iff₀ (norm_pos_iff.mpr ne)] at bound

/-- An orbit visit in physical coordinates gives membership of the corresponding mark. -/
public lemma scale_visit (ne : dyn x m ≠ 0) (u : physical m x '' E = U)
    (q : ((quad x)^[m+1])^[j] 0 ∈ U) : (mark m j).eval x ∈ E := by
  rw [scale_back ne u, eval_mark]
  exact mem_image_of_mem _ q

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
