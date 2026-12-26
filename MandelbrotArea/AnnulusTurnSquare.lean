module

public import MandelbrotArea.AnnulusTurnBasic

/-!
# Lifting a square with prescribed initial point

Lift first through the disk covering, then use the channel of a
chosen end to express the lift in its strip.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {U : Set ℂ} {P : ℂ → ℂ} {x : ℂ} {H : I × I → ℂ}

public theorem Projection.square (d : Projection U P) (o : IsOpen U)
    (c : Continuous H) (m : ∀ b, H b ∈ U) (a : x ∈ disk) (e : P x = H (0,0)) :
    ∃ Q : I × I → ℂ, Continuous Q ∧ (∀ b, Q b ∈ disk) ∧
      (∀ b, P (Q b) = H b) ∧ Q (0,0) = x := by
  have v : Convex ℝ I := convex_Icc 0 1
  let _ : ContractibleSpace I := v.contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  let _ : LocallyPathConnectedSpace I := v.locallyPathConnectedSpace
  let F : C(I × I,ℂ) := ⟨H,c⟩
  obtain ⟨G,⟨base,over⟩,_⟩ := (d.cover o).existsUnique_continuousMap_lifts F
    (a₀ := (0,0)) (e₀ := ⟨x,a⟩) e m
  exact ⟨fun b => (G b).val,continuous_subtype_val.comp G.continuous,
    fun b => (G b).property,fun b => congrFun over b,congrArg Subtype.val base⟩

public theorem Layout.square (S : Layout Idx) (i : Idx)
    (c : Continuous H) (m : ∀ b, H b ∈ S.region)
    (a : x ∈ band 1) (e : S.strip i x = H (0,0)) :
    ∃ Q : I × I → ℂ, Continuous Q ∧ (∀ b, Q b ∈ band 1) ∧
      (∀ b, S.strip i (Q b) = H b) ∧ Q (0,0) = x := by
  have k := (S.turn i).ordered.toEnds
  obtain ⟨G,u,v,w,r⟩ := S.cover.square S.domain c m (k.to_disk a)
    ((k.project S.cover a).symm.trans e)
  refine ⟨channel (S.left i) (S.right i) ∘ G,k.channel_reg.continuousOn.comp_continuous u v,
    fun b => k.to_band (v b),?_,?_⟩
  · intro b
    exact (k.project S.cover (k.to_band (v b))).trans
      ((congrArg S.proj (k.inverse.1 (v b))).trans (w b))
  rw [comp_apply,r,k.inverse.2 a]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
