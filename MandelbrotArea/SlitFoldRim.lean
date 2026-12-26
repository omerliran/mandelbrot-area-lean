module

public import MandelbrotArea.SlitFoldBasic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The boundary of a trimmed homotopy square

Two adjacent sides form a connected set. To prescribe all four sides,
interpolate between the two paths and correct the values at the trim
times by a second interpolation. Only the boundary values of this
continuous plane map will be used.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {γ η : C(I,ℂ)} {v w : I}

public theorem trimRim.closed (v w : I) : IsClosed (trimRim v w) := by
  rw [trimRim,Set.insert_eq (0:I) {1},Set.insert_eq v {w}]
  exact ((isClosed_singleton.union isClosed_singleton).prod isClosed_Icc).union
    (isClosed_univ.prod (isClosed_singleton.union isClosed_singleton))

public theorem trimRim.connected (h : v ≤ w) : IsConnected (trimRim v w) := by
  have corner (a b : I) (e : b ∈ Icc v w) :
      IsConnected (({a} ×ˢ Icc v w) ∪ (univ ×ˢ {b})) :=
    IsConnected.union ⟨(a,b),⟨rfl,e⟩,mem_univ _,rfl⟩
      (isConnected_singleton.prod (isConnected_Icc h)) (isConnected_univ.prod isConnected_singleton)
  rw [trimRim,Set.insert_eq (0:I) {1},Set.insert_eq v {w},union_prod,prod_union,
    union_union_union_comm]
  exact IsConnected.union ⟨(0,w),Or.inl ⟨rfl,h,le_rfl⟩,Or.inr ⟨mem_univ _,rfl⟩⟩
    (corner 0 v ⟨le_rfl,h⟩) (corner 1 w ⟨h,le_rfl⟩)

/-- The correction vanishes at both original paths by the four
corner identities. No interior avoidance is asserted. -/
public theorem trimRim.stitch (h : v < w) {A B : C(I,ℂ)}
    (g : γ v = A 0) (k : γ w = B 0) (r : η v = A 1) (l : η w = B 1) :
    ∃ V : I × I → ℂ, ContinuousOn V (trimRim v w) ∧
      (∀ t ∈ Icc v w, V (0,t) = γ t ∧ V (1,t) = η t) ∧
      (∀ s, V (s,v) = A s ∧ V (s,w) = B s) := by
  let L (z : I × I) := γ z.2 + (z.1.val : ℂ) * (η z.2 - γ z.2)
  let u (t : I) : ℂ := ((t.val - v.val) / (w.val - v.val) : ℝ)
  have start (t : I) : L (0,t) = γ t := by simp [L]
  have finish (t : I) : L (1,t) = η t := by simp [L]
  have left : u v = 0 := by simp [u]
  have right : u w = 1 := by
    have d : v.val < w.val := h
    simp only [u,div_self (sub_pos.mpr d).ne',Complex.ofReal_one]
  let V (z : I × I) := L z + ((1 - u z.2) * (A z.1 - L (z.1,v)) +
    u z.2 * (B z.1 - L (z.1,w)))
  have cont : Continuous V := by unfold V L u; fun_prop
  refine ⟨V,cont.continuousOn,?_,?_⟩
  · intro t _
    simp [V,start,finish,g,k,r,l]
  intro s
  simp [V,left,right]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
