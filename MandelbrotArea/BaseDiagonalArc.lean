module

public import MandelbrotArea.BaseDiagonalBasic
import MandelbrotArea.MarkedJoinSkips
import MandelbrotArea.SingleCutTurn

/-!
# Reversing and joining arcs with two representatives
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M U S : Set ℂ} {a c z : ℂ}

public theorem DualArc.back (d : DualArc M U S a c) : DualArc M U S c a := by
  obtain ⟨γ,rfl,rfl,h,η,e,k⟩ := d
  refine ⟨reverseMarks γ,by simp [reverseMarks],by simp [reverseMarks],?_,
    reverseMarks η,e.back,?_⟩
  · exact fun t p q ↦ h (unitInterval.symm t)
      (mt unitInterval.symm_eq_zero.mp q) (mt unitInterval.symm_eq_one.mp p)
  exact fun t p q ↦ k (unitInterval.symm t)
    (mt unitInterval.symm_eq_zero.mp q) (mt unitInterval.symm_eq_one.mp p)

/-- At a common point outside the marks and the tested set,
both pairs of representatives can be concatenated. -/
public theorem DualArc.splice (d : DualArc M U S a z) (e : DualArc M U S z c)
    (u : z ∈ U) (f : z ∉ M) (q : z ∉ S) : DualArc M U S a c := by
  obtain ⟨γ,i,rfl,h,v⟩ := d
  obtain ⟨η,j,l,k,w⟩ := e
  refine ⟨Windows.splice γ η j.symm,(splice_zero j.symm).trans i,
    (splice_one j.symm).trans l,?_,v.splice w j.symm f q⟩
  intro t p r
  exact not_not.mp (splice_avoids (M := Uᶜ) (fun y a b ↦ not_not.mpr (h y a b))
    (fun y a b ↦ not_not.mpr (k y a b)) j.symm (not_not.mpr u) t p r)

public theorem DualArc.of_joined (u : U ⊆ Mᶜ) (v : JoinedIn (U ∩ Sᶜ) a c) :
    DualArc M U S a c := by
  obtain ⟨γ,h⟩ := v
  refine ⟨γ.toContinuousMap,γ.source,γ.target,fun t _ _ ↦ (h t).1,
    γ.toContinuousMap,?_,fun t _ _ ↦ (h t).2⟩
  exact JoinedIn.refl ⟨rfl,rfl,fun t _ _ ↦ u (h t).1⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
