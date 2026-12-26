module

public import MandelbrotArea.LaneSquareBasic

/-!
# A continuous direction along a whole lane rim
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx}

private theorem gate_direction_cont {C : ℂ → ℂ} {K : Set ℂ} {dir f : I → ℂ}
    (d : ClosedChart C K) (base : Continuous f)
    (norm_one : ∀ u, ‖dir u‖ = 1) (tip : ∀ u, C (dir u) = f u) :
    Continuous dir := by
  obtain ⟨R, large, reg, inj⟩ := d.extend
  have inside (u : I) : dir u ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((norm_one u).trans_lt large)
  have eq : invFunOn C (ball 0 R) ∘ f = dir := by
    funext u
    rw [comp_apply, ← tip u]
    exact inj.leftInvOn_invFunOn (inside u)
  rw [← eq, continuous_iff_continuousAt]
  intro u
  have regInv := inverse_analytic isOpen_ball inj (inside u) (reg _ (inside u))
  rw [tip u] at regInv
  exact regInv.continuousAt.comp base.continuousAt

public theorem gate_exists (l : Lane S) (a : Bool) : Nonempty (Gate l a) := by
  obtain ⟨i, k, left, right⟩ := l.rep.rim_labels
  have portals : ∃ j, ∀ u : I, ∃ w : ℂ, ‖w‖ = 1 ∧ S.chart j w = l.core u (rimTime a) := by
    cases a with
    | false => exact ⟨i, fun u => left _ (l.along_mem u)⟩
    | true => exact ⟨k, fun u => right _ (l.along_mem u)⟩
  obtain ⟨j, h⟩ := portals
  choose dir norm_one tip using h
  refine ⟨⟨j, dir, ?_, norm_one, tip⟩⟩
  have c : Continuous (fun u : I => (u, rimTime a)) := continuous_id'.prodMk continuous_const
  exact gate_direction_cont (S.closedChart j) (l.core_cont.comp c) norm_one tip

end MandelbrotArea.Periods.Renorm.Coverage.Surface
