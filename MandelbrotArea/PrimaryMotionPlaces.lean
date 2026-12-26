module

public import MandelbrotArea.PrimaryMotionBasic
import MandelbrotArea.PrimaryLiftSame

/-!
# Change of ordered markings

A placement carries marked path homotopies and peripheral representatives
to the new marked plane. Reversing a track also resets its initial
placement to the identity.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x y : ℂ} {γ η : C(I,ℂ)} {F : ℂ ≃ₜ ℂ}
  {α : I → ℂ} {R B : I → ℂ ≃ₜ ℂ}

public theorem Places.symm (h : Places m x y F) : Places m y x F.symm :=
  fun i p ↦ F.symm_apply_eq.mpr (h i p).symm

public theorem Places.mem (h : Places m x y F) (z : ℂ) : F z ∈ labels m y ↔ z ∈ labels m x := by
  constructor
  · rintro ⟨i,p,e⟩
    exact ⟨i,p,F.injective ((h i p).trans e)⟩
  rintro ⟨i,p,rfl⟩
  exact ⟨i,p,(h i p).symm⟩

public theorem Places.same (h : Places m x y F) (w : Same (labels m x) γ η) :
    Same (labels m y) (moved F γ) (moved F η) := by
  obtain ⟨H,k,a,b,d,e,s⟩ := w.square
  exact same_square (F ∘ H) (F.continuous.comp k)
    (fun u ↦ congrArg F (a u)) (fun u ↦ congrArg F (b u))
    (fun u ↦ congrArg F (d u)) (fun u ↦ congrArg F (e u))
    (fun z l r ↦ mt (h.mem _).mp (s z l r))

public theorem Places.horizontal (h : Places m x y F) (v : Horizontal (labels m x) γ) :
    Horizontal (labels m y) (moved F γ) :=
  ⟨(h.mem _).mpr v.1,(h.mem _).mpr v.2.1,rfl,rfl,
    fun u l r ↦ mt (h.mem _).mp (v.2.2.2.2 u l r)⟩

public theorem Places.peripheral (h : Places m x y F) (w : Peripheral (labels m x) γ) :
    Peripheral (labels m y) (moved F γ) := by
  intro W hW
  obtain ⟨η,e,v⟩ := w (F ⁻¹' W) (F.continuous.continuousAt.preimage_mem_nhds hW)
  exact ⟨moved F η,h.same e,v⟩

/-- The return track starts at the old final parameter. Undo its
placement first, so that the reversed track starts at the identity. -/
public theorem Track.reverse (h : Track m α B R) :
    Track m (fun t => α (unitInterval.symm t)) (fun t => (B 1).symm.trans (B (unitInterval.symm t)))
      (fun t => R (unitInterval.symm t)) := by
  have c : Continuous (fun z : I × ℂ ↦ unitInterval.symm z.1) :=
    unitInterval.continuous_symm.comp continuous_fst
  have r : Continuous (fun z : I × ℂ ↦ (unitInterval.symm z.1,z.2)) := c.prodMk continuous_snd
  refine ⟨h.cont.comp unitInterval.continuous_symm,
    ⟨h.carry.direct.comp (c.prodMk ((B 1).symm.continuous.comp continuous_snd)),
      (B 1).continuous.comp (h.carry.back.comp r)⟩,
    ⟨h.pushes.direct.comp r,h.pushes.back.comp r⟩,?_,?_,fun t ↦ h.cycles _⟩
  · rw [unitInterval.symm_zero,Homeomorph.symm_trans_self]
  intro t i p
  rw [unitInterval.symm_zero,Homeomorph.trans_apply,(h.places 1).symm i p,h.places _ i p]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
