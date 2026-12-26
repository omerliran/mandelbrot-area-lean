module

public import MandelbrotArea.LateAccessBasic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.NormNum

/-!
# Square roots along a ray

A ray through zero at its start lifts first on the positive half-line.
The norm of the square controls the extension at zero for either choice
of sign. A nonzero initial root fixes the sign directly by lifting.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {a₁ : C(ℝ,ℂ)} {z : ℂ}

/-- Lift a ray with any prescribed starting root, allowing the initial
point to be the unique branch value of squaring. -/
public theorem ray_root (v : ∀ t : ℝ, 0 < t → a₁ t ≠ 0) (e : z^2 = a₁ 0) :
    ∃ a₂ : C(ℝ,ℂ), a₂ 0 = z ∧ ∀ t : ℝ, 0 ≤ t → a₂ t ^ 2 = a₁ t := by
  let f : C(ℝ,ℂ) := ⟨fun t ↦ a₁ (max t 0),
    a₁.continuous.comp (continuous_id'.max continuous_const)⟩
  have eq (t) (p : 0 ≤ t) : f t = a₁ t := congrArg a₁ (max_eq_left p)
  let cov := isCoveringMapOn_npow 2 (𝕜:=ℂ) (by norm_num)
  by_cases b : a₁ 0 = 0
  · have z₀ : z = 0 := eq_zero_of_pow_eq_zero (e.trans b)
    let S := Ioi (0:ℝ)
    let _ : ContractibleSpace S := (convex_Ioi (0:ℝ)).contractibleSpace ⟨1,one_pos⟩
    let _ : LocallyPathConnectedSpace S := isOpen_Ioi.locallyPathConnectedSpace
    let g : C(S,ℂ) := ⟨fun t ↦ a₁ t,a₁.continuous.comp continuous_subtype_val⟩
    obtain ⟨w,h⟩ := IsAlgClosed.exists_pow_nat_eq (a₁ 1) (by decide : 0 < 2)
    obtain ⟨L,⟨_,lift⟩,_⟩ := cov.existsUnique_continuousMap_lifts g
      (a₀:=⟨1,one_pos⟩) (e₀:=w) h (fun t ↦ v _ t.property)
    let H (t : ℝ) := if p : t ∈ S then L ⟨t,p⟩ else 0
    have regular : ContinuousOn H S := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact L.continuous.congr (fun t ↦ (show H t.val = L t from dite_eq_left t.property).symm)
    have square (t : ℝ) : H t ^ 2 = f t := by
      by_cases p : t ∈ S
      · rw [eq t (le_of_lt p),show H t = L ⟨t,p⟩ from dite_eq_left p]
        exact congrFun lift ⟨t,p⟩
      · have l : t ≤ 0 := not_lt.mp p
        rw [show H t = 0 from dite_eq_right p]
        simp [f,max_eq_right l,b]
    have cont : Continuous H := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      by_cases p : t ∈ S
      · exact regular.continuousAt (isOpen_Ioi.mem_nhds p)
      have zero : H t = 0 := dite_eq_right p
      have zero' : f t = 0 := by rw [← square,zero]; simp
      rw [ContinuousAt,zero]
      refine Metric.tendsto_nhds.mpr fun ε pos ↦ ?_
      filter_upwards [Metric.tendsto_nhds.mp (f.continuous.tendsto t)
        (ε^2) (sq_pos_of_pos pos)] with u hu
      rw [zero',dist_zero_right,← square,norm_pow] at hu
      rw [dist_zero_right]
      exact lt_of_pow_lt_pow_left₀ 2 pos.le hu
    exact ⟨⟨H,cont⟩,(show H 0 = 0 from dite_eq_right (lt_irrefl _)).trans z₀.symm,
      fun t p ↦ (square t).trans (eq t p)⟩
  · have ne (t : ℝ) : f t ≠ 0 := by
      rcases le_or_gt t 0 with l|l
      · simpa [f,max_eq_right l] using b
      rw [eq t l.le]
      exact v t l
    obtain ⟨L,⟨base,lift⟩,_⟩ := cov.existsUnique_continuousMap_lifts f
      (a₀:=0) (e₀:=z) (e.trans (eq 0 le_rfl).symm) ne
    exact ⟨L,base,fun t p ↦ (show L t ^ 2 = f t from congrFun lift t).trans (eq t p)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
