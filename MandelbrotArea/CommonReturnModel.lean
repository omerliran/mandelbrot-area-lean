module

public import MandelbrotArea.CommonReturnBasic
import MandelbrotArea.ReturnFrameUnique
import Mathlib.Analysis.Complex.Basic

/-!
# Quadratic-like models of limiting return charts

In the finite frames the source chart is odd. Any limiting pair of charts
retaining that symmetry gives a quadratic-like model by conjugating squaring.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x z : ℂ} {r : ℝ} {ψ φ : ℂ → ℂ}

/-- The centered source chart of a finite return is odd. -/
public theorem Frame.odd (h : Frame m x ψ φ) (p : z ∈ disk) : ψ (-z) = -ψ z := by
  have an : AnalyticOnNhd ℂ (fun w ↦ ψ (-w)) disk := fun w hw ↦
    (h.source.analytic _ (Charts.neg_mem hw)).comp analyticAt_id.neg
  have eq (w : ℂ) (hw : w ∈ disk) : normalized m x (ψ (-w)) = normalized m x (ψ w) := by
    rw [h.equation _ (Charts.neg_mem hw), h.equation w hw, neg_sq]
  rcases same_lift h.ne an h.source.analytic (by simpa using h.zero) h.zero eq with even | odd
  · have e := h.source.bij.injOn (Charts.neg_mem p) p (even z p)
    simp [CharZero.neg_eq_self_iff.mp e, h.zero]
  · exact odd z p

/-- The inverse source chart, squaring, and the target chart define the limiting
return on the open source. Its two preimages there differ by a sign. -/
public theorem chart_model (a : DiskMap ψ (ψ '' disk)) (t : DiskMap φ (φ '' disk))
    (s : ψ 0 = 0) (o : ∀ z ∈ disk, ψ (-z) = -ψ z)
    (p : r < 1) (v : ψ '' disk ⊆ φ '' closedBall 0 r) :
    ∃ f : ℂ → ℂ, (∀ z ∈ disk, f (ψ z) = φ (z^2)) ∧
      (0 ∈ filled f (ψ '' disk) → Model f (ψ '' disk) (φ '' disk)) := by
  let f := fun z ↦ φ ((invFunOn ψ disk z)^2)
  have eq (z : ℂ) (hz : z ∈ disk) : f (ψ z) = φ (z^2) := by
    unfold f
    rw [a.bij.invOn_invFunOn.1 hz]
  refine ⟨f, eq, fun h ↦ ?_⟩
  have l : Lift f φ (ψ '' disk) (φ '' disk) := ⟨t, ψ, a, s, eq⟩
  have sub : closedBall (0 : ℂ) r ⊆ disk := closedBall_subset_ball p
  have cp := (isCompact_closedBall _ _).image_of_continuousOn (t.analytic.continuousOn.mono sub)
  have cl := closure_minimal v cp.isClosed
  refine ⟨⟨l.open_source, l.open_target, cp.of_isClosed_subset isClosed_closure cl,
    cl.trans (image_mono sub), ?_, l.maps, l.proper, l.degree_two⟩, h, ?_, ?_⟩
  · intro y hy
    have sq : AnalyticAt ℂ (fun w ↦ (invFunOn ψ disk w)^2) y := (a.inverse y hy).pow 2
    exact AnalyticAt.comp (f := fun w ↦ (invFunOn ψ disk w)^2)
      (t.analytic _ (disk_square (invFunOn_mem hy))) sq
  · rintro _ ⟨w, hw, rfl⟩
    rw [← o w hw, eq _ (Charts.neg_mem hw), eq w hw, neg_sq]
    exact ⟨mem_image_of_mem _ (Charts.neg_mem hw), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [eq z hz, eq w hw] at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (t.bij.injOn (disk_square hz) (disk_square hw) e) with
      hzw | hzw
    · exact Or.inl (congrArg ψ hzw)
    · exact Or.inr ((congrArg ψ hzw).trans (o w hw))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
