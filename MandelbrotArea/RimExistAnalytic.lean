module

public import MandelbrotArea.RimExistBasic

/-!
# Regularity of the physical sheet over the exterior
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {j : ℕ} {x : ℂ} {G : ℂ → ℂ}

private theorem sheet_analytic (h : PhysicalSheet S (quad x)^[j] G)
    (m : ∀ i : ℕ, 0 < i → i ≤ j → (quad x)^[i] 0 ∉ S.region) :
    AnalyticOnNhd ℂ G disk := by
  induction j generalizing G with
  | zero =>
    intro z a
    apply (S.cover.analytic z a).congr
    filter_upwards [isOpen_ball.mem_nhds a] with w b
    exact (h.over w b).symm
  | succ j ih =>
    have c : Continuous (quad x) := continuousOn_univ.mp (iterate_entire x 1).continuousOn
    have k : PhysicalSheet S (quad x)^[j] (quad x ∘ G) :=
      ⟨c.comp_continuousOn h.cont,fun w b => (iterate_succ_apply (quad x) j (G w)).symm.trans
        (h.over w b)⟩
    have u := ih k (fun i l p => m i l (Nat.le_succ_of_le p))
    intro z a
    apply Extremal.unsquare (h.cont.continuousAt (isOpen_ball.mem_nhds a))
    · have v : AnalyticAt ℂ (fun w => (quad x ∘ G) w - x) z :=
        (u z a).fun_sub analyticAt_const
      simpa only [comp_apply,quad,add_sub_cancel_right] using v
    intro e
    apply m (j+1) (Nat.succ_pos j) le_rfl
    rw [← e,h.over _ a]
    exact S.cover.into a

public theorem PhysicalSheet.regular (h : PhysicalSheet S (quad x)^[j] G)
    (m : ∀ i : ℕ, 0 < i → i ≤ j → (quad x)^[i] 0 ∉ S.region) :
    AnalyticOnNhd ℂ G disk ∧ ∀ z ∈ disk, deriv G z ≠ 0 := by
  have u := sheet_analytic h m
  refine ⟨u,?_⟩
  intro z a d
  have e : (quad x)^[j] ∘ G =ᶠ[𝓝 z] S.proj := by
    filter_upwards [isOpen_ball.mem_nhds a] with w b
    exact h.over w b
  apply S.cover.reg S.domain a
  rw [← e.deriv_eq,deriv_comp z (iterate_entire x j _ (mem_univ _)).differentiableAt
    (u z a).differentiableAt,d,mul_zero]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
