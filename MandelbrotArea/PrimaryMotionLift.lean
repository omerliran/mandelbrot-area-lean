module

public import MandelbrotArea.PrimaryMotionBasic
import MandelbrotArea.PrimaryMotionPlaces
import MandelbrotArea.PrimaryMotionZero
import MandelbrotArea.PrimaryLiftSame
import MandelbrotArea.WindowTransferLiftPaths

/-!
# Transporting a primary lift along a track

The critical value follows the first positive label. Removing the push
and the translation therefore leaves a square with fixed zero set. Its
lift follows the prescribed label at each endpoint, and the projected
homotopy keeps the open part of each path away from every label.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {α : I → ℂ} {R B : I → ℂ ≃ₜ ℂ} {γ : C(I,ℂ)}

/-- The image of the unique critical point moves with the placement. -/
private lemma Track.critical_motion (h : Track m α B R) (p : 0 < m) (t : I) :
    R t (α t) = B t (R 0 (α 0)) := by
  have e (u : I) : R u (α u) = (quad (α u))^[1] 0 := by
    have v := (h.cycles u).cycle 0 (Nat.zero_le _)
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ p)] at v
    simpa [quad] using v
  rw [e t,e 0,h.places t 1 p]

/-- Lift the moving projection before imposing any endpoint conditions. -/
private lemma Track.lift_path (h : Track m α B R) (p : 0 < m) (γ : C(I,ℂ)) :
    ∃ H : I × I → ℂ, Continuous H ∧ (∀ u, H (0,u) = γ u) ∧ ∀ z : I × I,
      R z.1 (quad (α z.1) (H z)) = B z.1 (R 0 (quad (α 0) (γ z.2))) := by
  let ρ := projectPath (α 0) (R 0) γ
  let F (z : I × I) := (R z.1).symm (B z.1 (ρ z.2)) - α z.1
  have c : Continuous F :=
    (h.pushes.back.comp (continuous_fst.prodMk (h.carry.direct.comp
      (continuous_fst.prodMk (ρ.continuous.comp continuous_snd))))).sub
      (h.cont.comp continuous_fst)
  have start (u : I) : F (0,u) = γ u ^ 2 := by
    change (R 0).symm (B 0 (R 0 (quad (α 0) (γ u)))) - α 0 = _
    rw [h.origin,Homeomorph.refl_apply,id_eq,Homeomorph.symm_apply_apply,quad,add_sub_cancel_right]
  have zeros (z : I × I) : F z = 0 ↔ γ z.2 = 0 := by
    unfold F
    rw [sub_eq_zero,(R z.1).symm_apply_eq,h.critical_motion p z.1,(B z.1).injective.eq_iff]
    change R 0 (quad (α 0) (γ z.2)) = R 0 (α 0) ↔ _
    rw [(R 0).injective.eq_iff,quad]
    simp
  obtain ⟨H,cont,sq,base⟩ := lift_fixed_zeros F c γ start zeros
  refine ⟨H,cont,base,fun z ↦ ?_⟩
  rw [quad,sq]
  unfold F
  rw [sub_add_cancel,Homeomorph.apply_symm_apply]
  rfl

/-- A lift starting at a label has the same sign as the moving label
throughout the track. -/
private lemma Track.lift_endpoint (h : Track m α B R) {x : ℂ} (v : x ∈ labels m (α 0))
    {f : I → ℂ} (c : Continuous f) (b : f 0 = x)
    (l : ∀ t, R t (quad (α t) (f t)) = B t (R 0 (quad (α 0) x))) (t : I) :
    f t = B t x := by
  have eq (u : I) : f u ^ 2 = B u x ^ 2 := by
    have a := l u
    obtain ⟨i,q,rfl⟩ := v
    have k := Nat.le_of_lt_succ (Nat.mod_lt (i+1) (Nat.succ_pos m))
    rw [(h.cycles 0).cycle i q,h.places u _ k,← (h.cycles u).cycle i q,← h.places u i q] at a
    exact add_right_cancel ((R u).injective a)
  have z (u : I) : B u 0 = 0 := h.places u 0 (Nat.zero_le _)
  by_cases e : x = 0
  · simpa [e,z] using eq t
  have d (u : I) : B u x ≠ 0 := fun k ↦ e ((B u).injective (k.trans (z u).symm))
  have one (u : I) : (f u / B u x)^2 = 1 := by rw [div_pow,eq,div_self (pow_ne_zero 2 (d u))]
  have k : Continuous (fun u ↦ f u / B u x) :=
    c.div (h.carry.direct.comp (continuous_id'.prodMk continuous_const)) d
  have a := Carry.square_constant k (fun u w ↦ by simpa [w] using one u)
    (fun r s ↦ (one r).trans (one s).symm) t 0
  rw [b,h.origin,Homeomorph.refl_apply,id_eq,div_self e] at a
  exact (div_eq_one_iff_eq (d t)).mp a

/-- At the end of the track, the transported upstairs path admits a
representative projecting exactly to the transported downstairs path. -/
public theorem Track.lift (h : Track m α B R) (p : 0 < m)
    (v : Horizontal (labels m (α 0)) γ)
    (k : Horizontal (labels m (α 0)) (projectPath (α 0) (R 0) γ)) :
    ∃ ξ, Same (labels m (α 1)) (moved (B 1) γ) ξ ∧
      projectPath (α 1) (R 1) ξ = moved (B 1) (projectPath (α 0) (R 0) γ) := by
  obtain ⟨H,c,start,proj⟩ := h.lift_path p γ
  let J (z : I × I) := B 1 ((B z.1).symm (H z))
  have cont : Continuous J :=
    (B 1).continuous.comp (h.carry.back.comp (continuous_fst.prodMk c))
  have edge (u : I) (w : γ u ∈ labels m (α 0)) (t : I) : J (t,u) = moved (B 1) γ u := by
    have e := h.lift_endpoint w (f:=fun s ↦ H (s,u))
      (c.comp (continuous_id'.prodMk continuous_const)) (start u) (fun s ↦ proj (s,u)) t
    change B 1 ((B t).symm (H (t,u))) = B 1 (γ u)
    rw [e,Homeomorph.symm_apply_apply]
  have avoid (z : I × I) (u : z.2 ≠ 0) (w : z.2 ≠ 1) : J z ∉ labels m (α 1) := by
    unfold J
    rw [(h.places 1).mem,(h.places z.1).symm.mem]
    rintro ⟨i,q,e⟩
    apply k.2.2.2.2 z.2 u w
    apply ((h.places z.1).mem _).mp
    refine ⟨(i+1)%(m+1),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m)),?_⟩
    rw [← (h.cycles z.1).cycle i q,e,proj]
    rfl
  let ξ : C(I,ℂ) := ⟨fun u ↦ H (1,u),c.comp (continuous_const.prodMk continuous_id')⟩
  refine ⟨ξ,same_square J cont ?_ ?_ (edge 0 v.1) (edge 1 v.2.1) avoid,
    ContinuousMap.ext (fun u ↦ proj (1,u))⟩
  · intro u
    change B 1 ((B 0).symm (H (0,u))) = B 1 (γ u)
    rw [start,h.origin]
    rfl
  · intro u
    change B 1 ((B 1).symm (H (1,u))) = H (1,u)
    rw [Homeomorph.apply_symm_apply]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
