module

public import MandelbrotArea.ChosenReturnBasic

/-!
# Choosing the return inverse through the critical value
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x : ℂ} {V : Set ℂ} {β : ℂ → ℂ}

public theorem returnInverse_exists (a : DiskMap β V) (p : β 0 = (quad x)^[m+1] 0)
    (l : Disjoint V (rawPost x m)) : ∃ H, ReturnInverse x m V H := by
  have into : MapsTo (invFunOn β disk) V disk :=
    fun _ h => (invFunOn_pos (a.bij.surjOn h)).1
  have proj : Projection V β := by
    refine ⟨a.analytic, a.bij.image_eq, ?_⟩
    intro U _ _ sub z hz _
    exact ⟨invFunOn β disk, ⟨a.inverse.mono sub, fun _ h => into (sub h),
      fun _ h => a.bij.invOn_invFunOn.2 (sub h)⟩, a.bij.invOn_invFunOn.1 hz⟩
  have start : (quad x)^[m] x = β 0 := by
    rw [p, iterate_succ_apply, show quad x 0 = x by simp [quad]]
  obtain ⟨F, sheet, fix⟩ := rawSheet_through proj l center_disk start
  refine ⟨F ∘ invFunOn β disk, fun y h => (sheet.analytic _ (into h)).comp (a.inverse y h),
    fun _ h => (sheet.over _ (into h)).trans (a.bij.invOn_invFunOn.2 h), ?_⟩
  rw [← p, comp_apply, a.bij.invOn_invFunOn.1 center_disk, fix]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
