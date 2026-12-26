module

public import MandelbrotArea.DiskSystemBasic
import MandelbrotArea.ReturnFrameDisk
import MandelbrotArea.SourceSymmetry

/-!
# Univalent charts for the intermediate images of a return

The first quadratic step identifies every pair identified by the full
return. Hence on each subsequent image the remaining iterate is bijective
onto the physical target, and its analytic inverse lifts the target chart.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i : ℕ} {U V : Set ℂ} {x : ℂ} {ψ φ : ℂ → ℂ}

private lemma leg_bij (h : Lift ((quad x)^[m+1]) φ U V) (p : 0 < i) (q : i ≤ m) :
    BijOn ((quad x)^[m+1-i]) ((quad x)^[i] '' U) V := by
  have eq : (quad x)^[m+1-i] '' ((quad x)^[i] '' U) = V := by
    rw [← image_comp,← iterate_add,Nat.sub_add_cancel (by omega : i ≤ m+1),h.image_eq]
  rw [← eq]
  apply InjOn.bijOn_image
  obtain ⟨α,a,z,r⟩ := h.chart
  have c : Renorm.Charts x m U V α φ := ⟨a,h.target,z,r⟩
  rintro _ ⟨y,s,rfl⟩ _ ⟨w,t,rfl⟩ e
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ m+1)] at e
  have f := c.tail_injective (mem_image_of_mem _ s) (mem_image_of_mem _ t) e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [iterate_succ_apply,iterate_succ_apply,f]

private lemma leg_chart (h : Lift ((quad x)^[m+1]) φ U V) (p : 0 < i) (q : i ≤ m) :
    ∃ g : ℂ → ℂ, DiskMap g ((quad x)^[i] '' U) ∧
      ∀ w ∈ disk, (quad x)^[m+1-i] (g w) = φ w := by
  have b := leg_bij h p q
  have inv := b.invOn_invFunOn.symm.bijOn b.surjOn.mapsTo_invFunOn b.mapsTo
  refine ⟨invFunOn ((quad x)^[m+1-i]) ((quad x)^[i] '' U) ∘ φ,
    DiskMap.of_bij ?_ (inv.comp h.target.bij),fun _ hw =>
      b.invOn_invFunOn.2 (h.target.bij.mapsTo hw)⟩
  intro w hw
  have an : AnalyticAt ℂ (invFunOn ((quad x)^[m+1-i]) ((quad x)^[i] '' U)) (φ w) := by
    obtain ⟨z,hz,e⟩ := b.surjOn (h.target.bij.mapsTo hw)
    rw [← e]
    exact inverse_analytic (iterate_open x i U h.open_source) b.injOn hz
      (iterate_entire x _ _ (mem_univ _))
  exact an.comp (h.target.analytic w hw)

/-- The physical target chart and its lifts along all the univalent legs. -/
public theorem Frame.legs (h : Frame m x ψ φ) : ∃ G, Legs m x ψ φ G := by
  have a := h.physical_lift
  choose! F k using fun i (p : 0 < i) (q : i ≤ m) => leg_chart a p q
  let G : ℕ → ℂ → ℂ := fun i => if i = 0 then physical m x ∘ φ else F i
  have eq (i) (p : 0 < i) : G i = F i := ite_eq_right p.ne'
  refine ⟨G,rfl,?_,?_,?_⟩
  · rintro (_|i) q
    · change DiskMap (physical m x ∘ φ) ((physical m x ∘ φ) '' disk)
      rw [a.target.bij.image_eq]
      exact a.target
    rw [eq _ (Nat.succ_pos i),(k _ (Nat.succ_pos i) q).1.bij.image_eq]
    exact (k _ (Nat.succ_pos i) q).1
  · intro i p q
    rw [eq i p]
    exact (k i p q).1.bij.image_eq
  intro i p q
  rw [eq i p]
  exact (k i p q).2

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
