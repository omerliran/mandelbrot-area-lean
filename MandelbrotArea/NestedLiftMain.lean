module

public import MandelbrotArea.NestedLiftInj
public import MandelbrotArea.NestedLiftDeform
public import MandelbrotArea.NestedLiftStage
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The full inverse image of a nested exterior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {U V K L : Set ℂ}
  {f g F P C : ℂ → ℂ} {x y z : ℂ} {γ β : I → ℂ} {H : I × I → ℂ}
  {A : I × ℂ → ℂ}

/-- All sheets over the smaller exterior are reached. -/
public theorem NestedEnds.surj [Fintype Idx] (h : NestedEnds B D)
    (f₀ : Raises D.proj B.proj disk F) :
    SurjOn F disk (disk ∩ D.proj ⁻¹' B.region) := by
  rintro z ⟨hz,hb⟩
  obtain ⟨δ,c,m,g,r⟩ := disk_path (f₀.into center_disk) hz
  have a : D.proj (δ 0) = B.proj 0 := by rw [g,f₀.over 0 center_disk]
  have b : D.proj (δ 1) ∈ B.region := r ▸ (show D.proj z ∈ B.region from hb)
  obtain ⟨H,w,u,d,l,p,q⟩ := h.deform
    (D.cover.analytic.continuousOn.comp_continuous c m) (fun t => D.cover.into (m t))
    (show D.proj (δ 0) ∈ B.region by rw [a]; exact B.cover.into center_disk) b
  obtain ⟨γ,s,n,e,v⟩ := B.cover.path B.domain
    (γ := fun t => H (1,t)) (w.comp (continuous_const.prodMk continuous_id)) l center_disk
    ((p 1).trans a).symm
  refine ⟨γ 1,n 1,?_⟩
  have z₀ : δ 1 = (F ∘ γ) 1 := by
    apply D.cover.same_end D.domain c (f₀.analytic.continuousOn.comp_continuous s n)
      m (fun t => f₀.into (n t)) w u d _ p q
    · rw [comp_apply,v,g]
    exact fun t => (e t).symm.trans (f₀.over _ (n t)).symm
  exact z₀.symm.trans r

/-- The lifted inclusion identifies its domain with the full
inverse image of the original exterior in the later covering disk. -/
public theorem NestedEnds.bij [Fintype Idx] (h : NestedEnds B D)
    (f₀ : Raises D.proj B.proj disk F) :
    BijOn F disk (disk ∩ D.proj ⁻¹' B.region) := by
  refine ⟨fun z hz => ⟨f₀.into hz,?_⟩,h.inj f₀,h.surj f₀⟩
  change D.proj (F z) ∈ B.region
  rw [f₀.over _ hz]
  exact B.cover.into hz

public theorem NestedEnds.disk_map [Fintype Idx] (h : NestedEnds B D) :
    ∃ F, Raises D.proj B.proj disk F ∧ DiskMap F (disk ∩ D.proj ⁻¹' B.region) := by
  obtain ⟨F,g⟩ := h.lift
  exact ⟨F,g,DiskMap.of_bij g.analytic (h.bij g)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
