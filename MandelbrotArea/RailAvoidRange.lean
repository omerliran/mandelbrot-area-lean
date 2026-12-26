module

public import MandelbrotArea.RailAvoidBasic

/-!
# Closed ranges of first-arrival paths
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {M N : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {L L' : ℝ → ℂ} {cL : ContinuousOn L (Icc 0 1)} {cL' : ContinuousOn L' (Icc 0 1)}
  {α β α' β' : ℝ} {ω ω' : List C(I,ℂ)}

public theorem Arrival.path_range (u : Arrival f p cL α a β b ω) :
    range u.path = L '' Icc α β := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,leafTime_closed u.lt.le t,rfl⟩
  · rintro _ ⟨x,h,rfl⟩
    have d := sub_pos.mpr u.lt
    let t : I := ⟨(x-α)/(β-α),div_nonneg (sub_nonneg.mpr h.1) d.le,
      (div_le_one d).mpr (sub_le_sub h.2 le_rfl)⟩
    refine ⟨t,?_⟩
    change L (leafTime α β t) = L x
    apply congrArg L
    change α + (β-α) * ((x-α)/(β-α)) = x
    rw [mul_div_cancel₀ _ d.ne',add_sub_cancel]

public theorem Arrival.path_pair (u : Arrival f p cL α a β b ω)
    (v : Arrival f p cL' α' a β' b ω')
    (s : ∀ x ∈ Icc α β, ∀ y ∈ Icc α' β', L x ≠ L' y) :
    Disjoint (range u.path) (range v.path) := by
  rw [u.path_range,v.path_range]
  apply disjoint_left.mpr
  rintro _ ⟨x,h,rfl⟩ ⟨y,k,e⟩
  exact s x h y k e.symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
