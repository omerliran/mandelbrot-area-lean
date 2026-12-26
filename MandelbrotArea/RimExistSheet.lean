module

public import MandelbrotArea.RimExistBasic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.NormNum

/-!
# A physical sheet through a prescribed inverse point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {m j : ℕ} {x y z : ℂ} {P : ℂ ≃ₜ ℂ}
  {G : ℂ → ℂ}

/-- Take one inverse step through the push by lifting a nonvanishing
radicand on the simply connected disk. -/
private theorem push_sheet_step (b : ContinuousOn G disk) (n : ∀ w ∈ disk, G w ≠ P x)
    (a : z ∈ disk) (p : G z = (P ∘ quad x) y) :
    ∃ R : ℂ → ℂ, ContinuousOn R disk ∧ R z = y ∧ ∀ w ∈ disk, (P ∘ quad x) (R w) = G w := by
  let _ : SimplyConnectedSpace disk := disk_simple
  let _ : LocallyPathConnectedSpace disk := open_disk.locallyPathConnectedSpace
  let D : C(↥disk,ℂ) := ⟨fun w => P.symm (G w) - x,
    (P.symm.continuous.comp b.domRestrict).sub continuous_const⟩
  have e : y^2 = D ⟨z,a⟩ := by
    change y^2 = P.symm (G z) - x
    rw [p,comp_apply,P.symm_apply_apply,quad,add_sub_cancel_right]
  have u (w : ↥disk) : D w ≠ 0 :=
    sub_ne_zero.mpr (fun h => n w w.property (P.symm_apply_eq.mp h))
  obtain ⟨L,⟨base,over⟩,_⟩ := (isCoveringMapOn_npow 2 (𝕜 := ℂ) (by norm_num)
    ).existsUnique_continuousMap_lifts D (a₀ := ⟨z,a⟩) (e₀ := y) e u
  let R (w : ℂ) := if h : w ∈ disk then L ⟨w,h⟩ else y
  have val (w) (h : w ∈ disk) : R w = L ⟨w,h⟩ := dite_eq_left h
  refine ⟨R, ?_, (val z a).trans base, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun w => (val w w.property).symm
  intro w h
  have sq : L ⟨w,h⟩ ^ 2 = P.symm (G w) - x := congrFun over ⟨w,h⟩
  rw [comp_apply,val w h,quad,sq,sub_add_cancel,P.apply_symm_apply]

public theorem sheet_exists (c : Cycles m x P) (e : S.marks = labels m x)
    (a : z ∈ disk) (p : (P ∘ quad x)^[j] y = S.proj z) :
    ∃ G : ℂ → ℂ, PhysicalSheet S (P ∘ quad x)^[j] G ∧ G z = y := by
  induction j generalizing y with
  | zero => exact ⟨S.proj, ⟨S.cover.analytic.continuousOn, fun _ _ => rfl⟩, p.symm⟩
  | succ j ih =>
    rw [iterate_succ_apply] at p
    obtain ⟨G,h,d⟩ := ih p
    have zero : (0:ℂ) ∈ labels m x := ⟨0,Nat.zero_le _,rfl⟩
    have mark : P x ∈ labels m x := by simpa [quad] using c.maps zero
    have n (w) (u : w ∈ disk) : G w ≠ P x := by
      intro t
      apply h.avoids u
      rw [mem_preimage, t, e]
      exact c.maps.iterate j mark
    obtain ⟨R,b,f,l⟩ := push_sheet_step h.cont n a d
    refine ⟨R, ⟨b, fun w u => ?_⟩, f⟩
    rw [iterate_succ_apply, l w u, h.over w u]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
