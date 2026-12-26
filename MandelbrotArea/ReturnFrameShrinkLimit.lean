module

public import MandelbrotArea.ReturnFrameShrink
public import MandelbrotArea.ReturnFrameUnique

/-!
# Identification of limits of centered lifts

The equation fixes a limiting source chart up to an overall sign.
Both signs give the same image on every concentric subdisk.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {t : ℝ} {ψ φ g : ℂ → ℂ}

public theorem lift_identification (h : Frame m x ψ φ) (a : AnalyticOnNhd ℂ g disk)
    (p : 0 < t) (q : t < 1) (y : g 0 = 0)
    (e : ∀ z ∈ disk, normalized m x (g z) = shrink φ (t^2) (z^2)) :
    DiskMap g (g '' disk) ∧ ‖deriv g 0‖ = t * ‖deriv ψ 0‖ ∧
    ∀ r ≤ 1, g '' ball 0 r = ψ '' ball 0 (t*r) := by
  have b := shrink_chart h.source p q
  have zero : shrink ψ t 0 = 0 := by rw [shrink, mul_zero, h.zero]
  have eq (z : ℂ) (hz : z ∈ disk) :
      normalized m x (shrink ψ t z) = shrink φ (t^2) (z^2) := by
    rw [shrink, h.equation _ (shrink_mem p q hz), mul_pow, shrink, Complex.ofReal_pow]
  have equal (z : ℂ) (hz : z ∈ disk) :
      normalized m x (g z) = normalized m x (shrink ψ t z) :=
    (e z hz).trans (eq z hz).symm
  have even (z : ℂ) (hz : z ∈ disk) :
      normalized m x (shrink ψ t (-z)) = normalized m x (shrink ψ t z) := by
    rw [eq _ (Charts.neg_mem hz), eq _ hz, neg_sq]
  have images {r : ℝ} (hr : r ≤ 1) :=
    same_image h.ne a b.analytic y zero equal even b.bij.injOn hr
  refine ⟨DiskMap.of_bij a (InjOn.bijOn_image ?_),
    (images le_rfl).2.trans (shrink_norm h.source.analytic p),
    fun r hr ↦ (images hr).1.trans (shrink_image ψ p r)⟩
  intro z hz w hw k
  apply b.bij.injOn hz hw
  rcases same_lift h.ne a b.analytic y zero equal with j | j
  · rwa [← j z hz, ← j w hw]
  · rw [j z hz, j w hw] at k
    exact neg_injective k

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
