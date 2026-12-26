module

public import MandelbrotArea.PrimaryLiftMarked
import MandelbrotArea.PrimaryLiftShrink
import MandelbrotArea.SolidDisk
import MandelbrotArea.TargetChart

/-!
# Contracting a compactly supported map in a marked disk
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {D K : Set ℂ} {ψ : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {r : ℝ}

/-- Put the homotopy in the given chart and extend by the identity.
The two formulas agree outside the image of a compact subdisk. -/
private lemma extend_contraction (d : DiskMap ψ D) (q : r < 1)
    {F : I × ℂ → ℂ} (c : ContinuousOn F (univ ×ˢ disk))
    (m : ∀ u, ∀ z ∈ disk, F (u,z) ∈ disk)
    (v : ∀ u, ∀ z ∈ disk, r ≤ ‖z‖ → F (u,z) = z) :
    ∃ H : I × ℂ → ℂ, Continuous H ∧
      (∀ u, ∀ z ∈ disk, H (u,ψ z) = ψ (F (u,z))) ∧ ∀ u, ∀ z ∉ D, H (u,z) = z := by
  let g (w : I × ℂ) := (w.1,invFunOn ψ disk w.2)
  let H (w : I × ℂ) := if w.2 ∈ D then ψ (F (g w)) else w.2
  have e (u : I) (z : ℂ) (hz : z ∈ disk) : H (u,ψ z) = ψ (F (u,z)) := by
    simp only [H,g,ite_eq_left (d.bij.mapsTo hz),d.bij.invOn_invFunOn.1 hz]
  have out (u : I) (z : ℂ) (hz : z ∉ D) : H (u,z) = z := ite_eq_right hz
  refine ⟨H,?_,e,out⟩
  have a : ContinuousOn g (univ ×ˢ D) :=
    continuousOn_fst.prodMk (d.inverse.continuousOn.comp continuousOn_snd (fun _ h => h.2))
  have b : MapsTo g (univ ×ˢ D) (univ ×ˢ disk) :=
    fun _ h => ⟨mem_univ _,(invFunOn_pos (d.bij.surjOn h.2)).1⟩
  have i : ContinuousOn H (univ ×ˢ D) := by
    refine (d.analytic.continuousOn.comp (c.comp a b)
      (fun w hw => m _ _ (b hw).2)).congr ?_
    exact fun _ hw => ite_eq_left hw.2
  let K := ψ '' closedBall 0 r
  have sub : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball q
  have k : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (d.analytic.continuousOn.mono sub)
  have j : ContinuousOn H (univ ×ˢ Kᶜ) := by
    refine continuousOn_snd.congr ?_
    rintro ⟨u,z⟩ ⟨_,hz⟩
    change z ∉ K at hz
    by_cases y : z ∈ D
    · obtain ⟨w,hw,rfl⟩ := d.bij.surjOn y
      have l : r ≤ ‖w‖ := le_of_not_gt fun h =>
        hz ⟨w,mem_closedBall_zero_iff.mpr h.le,rfl⟩
      exact (e u w hw).trans (congrArg ψ (v u w hw l))
    exact out u z y
  have o : IsOpen D := by
    rw [← d.bij.image_eq]
    exact d.openImage _ isOpen_ball Subset.rfl
  apply continuousOn_univ.mp
  refine (i.union_of_isOpen j (isOpen_univ.prod o)
    (isOpen_univ.prod k.isClosed.isOpen_compl)).mono ?_
  intro w _
  by_cases h : w.2 ∈ K
  · exact Or.inl ⟨mem_univ _,d.bij.mapsTo.image_subset (image_mono sub h)⟩
  exact Or.inr ⟨mem_univ _,h⟩

/-- Conjugation to the unit disk preserves the single marked point
and makes the support lie strictly inside a concentric subdisk. -/
private lemma disk_conjugate (d : DiskMap ψ D) (o : ψ 0 = 0) (a : P 0 = 0)
    (k : IsCompact K) (s : K ⊆ D) (t : ∀ z ∉ K, P z = z) :
    ∃ (f : ℂ → ℂ) (r : ℝ), 0 < r ∧ r < 1 ∧ ContinuousOn f disk ∧ MapsTo f disk disk ∧
      f 0 = 0 ∧ (∀ z ∈ disk, f z = 0 → z = 0) ∧
      (∀ z ∈ disk, r ≤ ‖z‖ → f z = z) ∧ ∀ z ∈ disk, ψ (f z) = P (ψ z) := by
  obtain ⟨r,p,q,u⟩ := Envelope.circle d k s
  have keep : MapsTo P D D := by
    intro z hz
    by_contra ne
    have e : P z = z := P.injective (t _ (fun j => ne (s j)))
    exact ne (e.symm ▸ hz)
  let f := invFunOn ψ disk ∘ (P ∘ ψ)
  have b : MapsTo (P ∘ ψ) disk D := keep.comp d.bij.mapsTo
  have c : ContinuousOn f disk :=
    d.inverse.continuousOn.comp (P.continuous.comp_continuousOn d.analytic.continuousOn) b
  have m : MapsTo f disk disk := fun _ hz => (invFunOn_pos (d.bij.surjOn (b hz))).1
  have e (z : ℂ) (hz : z ∈ disk) : ψ (f z) = P (ψ z) :=
    d.bij.invOn_invFunOn.2 (b hz)
  have z₀ : f 0 = 0 :=
    d.bij.injOn (m Charts.center_mem) Charts.center_mem (by rw [e _ Charts.center_mem,o,a])
  refine ⟨f,r,p,q,c,m,z₀,?_,?_,e⟩
  · intro z hz h
    apply d.bij.injOn hz Charts.center_mem
    apply P.injective
    rw [← e _ hz,← e _ Charts.center_mem,h,z₀]
  intro z hz l
  apply d.bij.injOn (m hz) hz
  rw [e _ hz]
  apply t
  intro h
  obtain ⟨w,hw,y⟩ := u h
  have eq := d.bij.injOn (ball_subset_ball q.le hw) hz y
  exact l.not_gt (eq ▸ mem_ball_zero_iff.mp hw)

/-- Contract a compactly supported homeomorphism fixing the marked
point through maps preserving both the disk and its punctured disk. -/
public theorem contract_supported (d : DiskMap ψ D) (o : ψ 0 = 0) (a : P 0 = 0)
    (k : IsCompact K) (s : K ⊆ D) (t : ∀ z ∉ K, P z = z) :
    ∃ F : I × ℂ → ℂ, Continuous F ∧ (∀ z, F (0,z) = z) ∧ (∀ z, F (1,z) = P z) ∧
      ∀ u, (∀ z ∈ D, F (u,z) ∈ D) ∧ F (u,0) = 0 ∧
        (∀ z ∈ D, F (u,z) = 0 → z = 0) ∧
        ∀ z ∉ D, F (u,z) = z := by
  obtain ⟨f,r,p,q,c,m,z₀,b,v,e⟩ := disk_conjugate d o a k s t
  obtain ⟨F,cF,l,r₁,g⟩ := contract_unit f p q c m z₀ b v
  obtain ⟨H,cH,onD,out⟩ := extend_contraction d q cF
    (fun u => (g u).1) (fun u => (g u).2.2.2)
  refine ⟨H,cH,?_,?_,?_⟩
  · intro z
    by_cases y : z ∈ D
    · obtain ⟨w,hw,rfl⟩ := d.bij.surjOn y
      rw [onD _ _ hw,l _ hw]
    exact out _ _ y
  · intro z
    by_cases y : z ∈ D
    · obtain ⟨w,hw,rfl⟩ := d.bij.surjOn y
      rw [onD _ _ hw,r₁ _ hw,e _ hw]
    exact (out _ _ y).trans (t _ (fun h => y (s h))).symm
  intro u
  obtain ⟨mem,zero,onlyZero,_⟩ := g u
  refine ⟨?_,?_,?_,out u⟩
  · intro z y
    obtain ⟨w,hw,rfl⟩ := d.bij.surjOn y
    rw [onD _ _ hw]
    exact d.bij.mapsTo (mem w hw)
  · simpa only [o,zero] using onD u 0 Charts.center_mem
  intro z y
  obtain ⟨w,hw,rfl⟩ := d.bij.surjOn y
  rw [onD _ _ hw]
  intro h
  have n := onlyZero w hw (d.bij.injOn (mem w hw) Charts.center_mem (h.trans o.symm))
  rw [n,o]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
