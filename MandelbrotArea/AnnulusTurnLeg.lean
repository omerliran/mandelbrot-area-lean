module

public import MandelbrotArea.AnnulusTurnRing
import MandelbrotArea.ReturnFrameOrbit

/-!
# Leg centers and separation of the primary holes

The first return mark lies in the interior of every layer used in the
block. In target coordinates it is zero, hence the center of each leg
lies inside its hole. The open leg disks are pairwise disjoint.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {r s : ℝ}
  {m n k u : ℕ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

public theorem leg_center (d : Windows.Block r b m n x ψ φ s G k)
    (l : u ≤ 8*(m+1)) (i : Fin (m+1)) :
    G i.val 0 ∈ interior (hole m x ψ φ s G k u i.val) := by
  have p := Nat.le_of_lt_succ i.isLt
  let j := k + turns m i.val u
  have q : 1+j ≤ n := by
    have := turns_bound p l
    have := d.depth
    unfold j
    omega
  have a : φ 0 ∈ interior (Windows.layer m x ψ φ s j) := by
    rw [d.frame.base.first]
    exact d.frame.layer_mark d.slice q
  let V := disk ∩ φ ⁻¹' interior (Windows.layer m x ψ φ s j)
  have o : IsOpen V :=
    d.frame.base.target.analytic.continuousOn.isOpen_inter_preimage open_disk isOpen_interior
  have h : IsOpen (G i.val '' V) := (d.legs.chart _ p).openImage _ o inter_subset_left
  have v : V ⊆ coords m x ψ φ s j :=
    inter_subset_inter_right _ (preimage_mono interior_subset)
  exact interior_maximal (image_mono v) h ⟨0,⟨center_disk,a⟩,rfl⟩

public theorem leg_isolated (d : Windows.Block r b m n x ψ φ s G k)
    (i : Fin (m+1)) (u : ℕ) :
    (G i.val '' disk) \ hole m x ψ φ s G k u i.val ⊆ (holes m x ψ φ s G k u)ᶜ := by
  have sep {a b' : ℕ} (t : a < b') (p : b' ≤ m) :
      Disjoint (G a '' disk) (G b' '' disk) := by
    have q : 0 < b' := (Nat.zero_le _).trans_lt t
    rw [d.legs.range b' q p]
    rcases Nat.eq_zero_or_pos a with rfl | h
    · rw [d.legs.first,image_comp]
      exact (d.frame.base.outside b' q p).symm
    rw [d.legs.range a h (t.le.trans p)]
    exact d.frame.base.tower a b' h t p
  rintro z ⟨v,w⟩ e
  obtain ⟨j,q,h⟩ := mem_iUnion₂.mp e
  have t : z ∈ G j '' disk := image_mono (f := G j)
    (show coords m x ψ φ s (k + turns m j u) ⊆ disk from inter_subset_left) h
  rcases lt_trichotomy i.val j with a | a | a
  · exact disjoint_left.mp (sep a q) v t
  · exact w (a.symm ▸ h)
  · exact disjoint_left.mp (sep a (Nat.le_of_lt_succ i.isLt)) t v

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
