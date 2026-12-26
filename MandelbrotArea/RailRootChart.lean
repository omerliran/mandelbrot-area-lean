module

public import MandelbrotArea.RailRootBasic

/-!
# A continuous square root on a closed chart away from a puncture
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {K : Set ℂ} {a : ℂ} {f : ℂ → ℂ}

public theorem ClosedChart.branch (d : ClosedChart f K) (n : a ∉ K) :
    ∃ F : ℂ → ℂ, BranchOn a K F := by
  obtain ⟨r, large, reg, inj, away⟩ := d.grow (U := {a}ᶜ)
    isClosed_singleton.isOpen_compl (subset_compl_singleton_iff.mpr n)
  have u : AnalyticOnNhd ℂ (fun z => f z - a) (ball 0 r) :=
    fun z h => (reg z h).sub analyticAt_const
  obtain ⟨R, analytic, _, sq⟩ := u.exists_root
    (fun _ h => sub_ne_zero.mpr (away h)) (by decide : 2 ≠ 0)
  rw [← d.image]
  refine ⟨R ∘ invFunOn f (ball 0 r), ?_, ?_⟩
  · rintro _ ⟨z, h, rfl⟩
    have m := closedBall_subset_ball large h
    have inv := inverse_analytic isOpen_ball inj m (reg z m)
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.comp ?_ inv.continuousAt
    rw [inj.leftInvOn_invFunOn m]
    exact (analytic z m).continuousAt
  · rintro _ ⟨z, h, rfl⟩
    have m := closedBall_subset_ball large h
    rw [comp_apply, inj.leftInvOn_invFunOn m, sq z m]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
