module

public import MandelbrotArea.EndReversalBasic
import Mathlib.Tactic.NormNum

/-!
# Reversing a loop inside a chart containing one mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U : Set ℂ} {x : ℂ} {τ : C(I,ℂ)} {f : ℂ → ℂ}

/-- Use the same unmarked midpoint for both cuts. -/
private theorem join_midpoint (d : CapChart M U x f) (h : Horizontal M τ)
    (m : ∀ t, τ t ∈ U) {z : ℂ} (p : τ midCut = z) :
    ∃ k : CapJoin M U U x x (pathPart τ 0 midCut) (ContinuousMap.const I z)
      (pathPart τ 1 midCut), Same M τ k.path := by
  have k := cap_join_parts h.2.2.2.2 midCut_in midCut_in
    (fun t _ => m t) (fun t _ => m t)
  have c (t : I) : τ (timePart midCut midCut t) = z := by rwa [timePart_self]
  have e : pathPart τ midCut midCut = ContinuousMap.const I z := ContinuousMap.ext c
  rw [(d.unique _ (m 0)).mp h.1,(d.unique _ (m 1)).mp h.2.1,e] at k
  exact ⟨k,k.recover h.2.2.2.2 midCut_in midCut_in
    (fun _ => rfl) (fun t => (c t).symm) (fun _ => rfl)⟩

public theorem CapChart.reverse (d : CapChart M U x f) (h : Horizontal M τ)
    (m : ∀ t, τ t ∈ U) : Same M τ (backPath τ) := by
  have a : Horizontal M (backPath τ) := by
    refine ⟨by rw [backPath_zero]; exact h.2.1,by rw [backPath_one]; exact h.1,rfl,rfl,?_⟩
    exact fun t l r => h.2.2.2.2 (unitInterval.symm t)
      (mt unitInterval.symm_eq_zero.mp r) (mt unitInterval.symm_eq_one.mp l)
  have b : unitInterval.symm midCut = midCut := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    norm_num [midCut]
  obtain ⟨k,u⟩ := join_midpoint d h m rfl
  obtain ⟨j,v⟩ := join_midpoint d a (fun t => m (unitInterval.symm t)) (congrArg τ b)
  exact u.trans ((k.fixed j d d).trans v.symm)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
