module

public import MandelbrotArea.PrimaryLiftEnds
import MandelbrotArea.PrimaryLiftSame
import MandelbrotArea.PrimaryLiftLabel
import MandelbrotArea.DiskSystemCompact
import MandelbrotArea.TargetChart

/-!
# Peripheral marked paths

Inside a disk containing only one mark, multiply the chart coordinates
by a positive factor. This keeps both endpoints at the mark and the
open part of the path off the marks.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}

/-- A marked path has representatives in every neighborhood of its start. -/
@[expose] public def Peripheral (M : Set ℂ) (γ : C(I,ℂ)) : Prop :=
  ∀ W ∈ 𝓝 (γ 0), ∃ η : C(I,ℂ), Same M γ η ∧ ∀ v, η v ∈ W

private lemma peripheral_disk {χ : ℂ → ℂ} {M : Set ℂ} (h : DiskMap χ D)
    (unique : ∀ z ∈ M, z ∈ D → z = χ 0) (v : Horizontal M γ) (d : ∀ w, γ w ∈ D) :
    Peripheral M γ := by
  intro W w
  rw [unique _ v.1 (d 0)] at w
  obtain ⟨δ,p,sub⟩ := Metric.mem_nhds_iff.mp
    ((h.analytic _ Charts.center_mem).continuousAt.preimage_mem_nhds w)
  let r := min δ 1
  have rp : 0 < r := lt_min p one_pos
  have rq : r ≤ 1 := min_le_right _ _
  let A (t : I) := max r (1 - t.val)
  have pos (t : I) : 0 < A t := rp.trans_le (le_max_left _ _)
  have small (t : I) : A t ≤ 1 := max_le rq (sub_le_self _ t.property.1)
  have start : A 0 = 1 := by simp [A,max_eq_right rq]
  have finish : A 1 = r := by simp [A,max_eq_left rp.le]
  have ca : Continuous A := continuous_const.max (continuous_const.sub continuous_subtype_val)
  let g := invFunOn χ disk ∘ γ
  have cg : Continuous g := h.inverse.continuousOn.comp_continuous γ.continuous d
  have disk_g (t : I) : g t ∈ disk := (invFunOn_pos (h.bij.surjOn (d t))).1
  have eq (t : I) : χ (g t) = γ t := h.bij.invOn_invFunOn.2 (d t)
  let H (z : I × I) := (A z.1 : ℂ) * g z.2
  have ch : Continuous H := (Complex.continuous_ofReal.comp (ca.comp continuous_fst)).mul
    (cg.comp continuous_snd)
  have bound (z : I × I) : ‖H z‖ < A z.1 := by
    unfold H
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pos _).le]
    exact mul_lt_of_lt_one_right (pos _) (mem_ball_zero_iff.mp (disk_g _))
  have inside (z : I × I) : H z ∈ disk := mem_ball_zero_iff.mpr ((bound z).trans_le (small _))
  let F := χ ∘ H
  have cf : Continuous F := h.analytic.continuousOn.comp_continuous ch inside
  let η : C(I,ℂ) := ⟨fun y ↦ F (1,y),cf.comp (continuous_const.prodMk continuous_id)⟩
  have fixed (t y : I) (l : γ y ∈ M) : F (t,y) = γ y := by
    have e := unique _ l (d y)
    have zero := h.bij.injOn (disk_g y) Charts.center_mem ((eq y).trans e)
    simp [F,H,zero,e]
  refine ⟨η,same_square F cf ?_ (fun _ ↦ rfl) (fun t ↦ fixed t 0 v.1)
    (fun t ↦ fixed t 1 v.2.1) ?_,?_⟩
  · intro y
    simp [F,H,start,eq]
  · intro z l r mem
    have hz := unique _ mem (h.bij.mapsTo (inside z))
    have zero := h.bij.injOn (inside z) Charts.center_mem hz
    have gy : g z.2 = 0 := (mul_eq_zero.mp zero).resolve_left
      (Complex.ofReal_ne_zero.mpr (pos z.1).ne')
    apply v.2.2.2.2 z.2 l r
    rw [← eq,gy,← hz]
    exact mem
  intro y
  have size : ‖H (1,y)‖ < A 1 := bound (1,y)
  rw [finish] at size
  exact sub (mem_ball_zero_iff.mpr (size.trans_le (min_le_left _ _)))

/-- Any marked class represented inside one initial piece is peripheral. -/
public theorem Tower.peripheral (h : Tower b m c ψ φ s G) (a : i ≤ m)
    (v : Horizontal (labels m c) γ) (q : Same (labels m c) γ η)
    (d : ∀ w, η w ∈ interior (piece m c ψ φ s G i 0)) : Peripheral (labels m c) γ := by
  obtain ⟨χ,z,e⟩ := h.disk_center a
  have unique : ∀ x ∈ labels m c, x ∈ interior (piece m c ψ φ s G i 0) → x = χ 0 := by
    rintro _ ⟨j,p,rfl⟩ t
    have u := interior_subset (h.marked p 0)
    rcases lt_trichotomy j i with l|l|l
    · exact (disjoint_left.mp (h.legs.piece_disjoint h.full.base l a s 0 0) u
        (interior_subset t)).elim
    · rw [l,e]
    exact (disjoint_left.mp (h.legs.piece_disjoint h.full.base l p s 0 0)
      (interior_subset t) u).elim
  intro W w
  rw [← q.zero] at w
  obtain ⟨ξ,k,f⟩ := peripheral_disk z unique (q.horizontal v) d W w
  exact ⟨ξ,q.trans k,f⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
