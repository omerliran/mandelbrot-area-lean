module

public import MandelbrotArea.HitGapBasic

/-!
# A terminal strip crossing in the original time interval of the gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {i : Idx} {Q F : ℂ → ℂ}
  {r t : ℝ} {L : ℝ → ℂ} {η : C(I,ℂ)} {ζ : I → ℂ}

public theorem StripArc.trace (g : StripArc B i Q η ζ) (u₀ : HighDeparture ζ)
    (e : EqOn (F ∘ ζ) η (Ioo 0 1)) (l : r < t) (q : ∀ u : I, η u = L (leafTime r t u)) :
    ∃ Z, StripTrace F (ζ '' (Ioo 0 1)) L Z (Ioo r t) := by
  let Z := ζ ∘ stripTime r t
  have clock : MapsTo (stripTime r t) (Ioo (min r t) (max r t)) (Ioo 0 1) :=
    fun _ m => stripTime_in m
  rw [show Ioo r t = Ioo (min r t) (max r t) by rw [min_eq_left l.le, max_eq_right l.le]]
  refine ⟨Z, g.cont.comp (stripTime_cont r t).continuousOn clock, ?_, ?_⟩
  · intro u m
    have h := (e (clock m)).trans (q _)
    rw [leafTime_stripTime m] at h
    exact h.symm
  intro d pos small
  obtain ⟨a, ha, b, hb, gap⟩ := g.crosses u₀ pos small
  let s := leafTime r t a
  let u := leafTime r t b
  have sub := ordConnected_Ioo.uIcc_subset (leafTime_in l.ne ha) (leafTime_in l.ne hb)
  have test : MapsTo Z (uIcc s u) (ζ '' Ioo 0 1) :=
    fun _ m => mem_image_of_mem ζ (clock (sub m))
  have dist_eq : dist (Z s) (Z u) = d := by
    simp only [Z, s, u, comp_apply, stripTime_leafTime l.ne]
    exact gap
  have ne : s ≠ u := by
    intro eq
    rw [eq, dist_self] at dist_eq
    exact pos.ne dist_eq
  rcases lt_or_gt_of_ne ne with w | w
  · rw [uIcc_of_le w.le] at sub test
    exact ⟨s, u, w, sub, dist_eq, test⟩
  rw [uIcc_of_ge w.le] at sub test
  exact ⟨u, s, w, sub, (dist_comm _ _).trans dist_eq, test⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
