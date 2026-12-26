module

public import MandelbrotArea.SimpleSaturation
public import MandelbrotArea.SimpleLift

/-!
# The protected fiber in successive central pullbacks

Each inverse component contains the central piece and avoids all other
pieces. Recenter its disk chart before lifting once more. Properness and
the single central fiber keep the inverse image of the central piece
connected at every depth.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

/-- A forward invariant connected set through zero identifies the
correct component after removing the first step of an iterate. -/
public lemma component_iterate_succ {g : ℂ → ℂ} {A Z : Set ℂ} (cont : Continuous g)
    (act : MapsTo g A A) (con : IsPreconnected A) (a : 0 ∈ A) (v : A ⊆ Z) (n : ℕ) :
    connectedComponentIn (g^[n+1] ⁻¹' Z) 0 =
      connectedComponentIn (g ⁻¹' connectedComponentIn (g^[n] ⁻¹' Z) 0) 0 := by
  rw [iterate_succ,preimage_comp]
  let F := g^[n] ⁻¹' Z
  let W := connectedComponentIn (g ⁻¹' F) 0
  have t : A ⊆ F := ((act.iterate n).mono_right v).subset_preimage
  have z : (0:ℂ) ∈ W := mem_connectedComponentIn (t (act a))
  have q : g 0 ∈ connectedComponentIn F 0 := con.subset_connectedComponentIn a t (act a)
  have s : g '' W ⊆ connectedComponentIn F 0 := by
    rw [connectedComponentIn_eq q]
    refine (isPreconnected_connectedComponentIn.image g cont.continuousOn).subset_connectedComponentIn
      ⟨0,z,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    exact connectedComponentIn_subset (g ⁻¹' F) 0 hx
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn z
      (fun x hx ↦ s ⟨x,hx,rfl⟩))
    (connectedComponentIn_mono 0 (preimage_mono (connectedComponentIn_subset _ _)))

variable {c : ℂ} {d : ℕ} {E : ℕ → Set ℂ} {Z : Set ℂ} {ψ : ℂ → ℂ}

/-- The intersection of the central disk with the inverse image of the
central piece is a continuum. No nesting of the disks is assumed. -/
public theorem Cycle.ladder (e : Cycle c d E) (disk : DiskMap ψ Z) (v : E 0 ⊆ Z)
    (miss : ∀ j, 0 < j → j < d → Disjoint Z (E j)) (n : ℕ) :
    let g := (quad c)^[d]
    let U := connectedComponentIn (g^[n] ⁻¹' Z) 0
    let L := U ∩ g^[n] ⁻¹' E 0
    (∃ φ, DiskMap φ U) ∧ IsCompact L ∧ IsPreconnected L := by
  let g := (quad c)^[d]
  let U (k : ℕ) := connectedComponentIn (g^[k] ⁻¹' Z) 0
  let L (k : ℕ) := U k ∩ g^[k] ⁻¹' E 0
  have act : MapsTo g (E 0) (E 0) := e.return_piece e.pos
  have con := (e.connected 0 e.pos).2
  have base (k) : E 0 ⊆ U k :=
    con.subset_connectedComponentIn e.critical ((act.iterate k).mono_right v).subset_preimage
  change (∃ φ, DiskMap φ (U n)) ∧ IsCompact (L n) ∧ IsPreconnected (L n)
  induction n with
  | zero =>
    have co : IsPreconnected Z := by
      rw [← disk.bij.image_eq]
      exact (convex_ball (0:ℂ) 1).isPreconnected.image ψ disk.analytic.continuousOn
    have u : U 0 = Z := co.connectedComponentIn (v e.critical)
    have l : L 0 = E 0 := by
      change U 0 ∩ E 0 = _
      rw [u,inter_eq_self_of_subset_right v]
    rw [u,l]
    exact ⟨⟨ψ,disk⟩,e.compact 0 e.pos,con⟩
  | succ n ih =>
    obtain ⟨⟨φ,t⟩,cp,pr⟩ := ih
    have m : g 0 ∈ L n := ⟨base n (act e.critical),act.iterate n (act e.critical)⟩
    have avoid : ∀ i : ℕ, 0 < i → i < d → (quad c)^[i] 0 ∉ U n := by
      intro i p b hi
      have r : (quad c)^[i] 0 ∈ E i := by
        simpa only [Nat.mod_eq_of_lt b] using e.critical_at i
      exact disjoint_left.mp (miss i p b) (connectedComponentIn_subset (g^[n] ⁻¹' Z) 0 hi)
        ((e.return_piece b).iterate n r)
    obtain ⟨z,hz,j⟩ := t.bij.surjOn m.1
    obtain ⟨χ,dt,bt,_⟩ := ReturnJet.rebase t hz
    have h : Lift g χ (U (n+1)) (U n) := by
      have r : U (n+1) = connectedComponentIn (g ⁻¹' U n) 0 :=
        component_iterate_succ (Julia.cont_point c d) act con e.critical v n
      rw [r]
      exact lift e.pos dt (bt.trans j) avoid
    have l : L (n+1) = U (n+1) ∩ g ⁻¹' L n := by
      ext x
      exact ⟨fun w ↦ ⟨w.1,h.maps w.1,w.2⟩,fun w ↦ ⟨w.1,w.2.2⟩⟩
    rw [l]
    obtain ⟨ν,db,_⟩ := h.chart
    have k := h.proper (L n) inter_subset_left cp
    exact ⟨⟨ν,db⟩,k,preconnected_preimage (Julia.cont_point c d) (iterate_open c d)
      h.open_source k pr m h.unique⟩

/-- Inside the central disk the entire inverse image of the central
piece is exactly its central pullback component. -/
public theorem protected_fiber_eq (e : Cycle c d E) (disk : DiskMap ψ Z) (v : E 0 ⊆ Z)
    (miss : ∀ j, 0 < j → j < d → Disjoint Z (E j)) (n : ℕ) :
    connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' Z) 0 ∩ (((quad c)^[d])^[n]) ⁻¹' E 0 =
      connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' E 0) 0 := by
  have m := (e.return_piece e.pos).iterate n e.critical
  exact Subset.antisymm
    ((e.ladder disk v miss n).2.2.subset_connectedComponentIn
      ⟨mem_connectedComponentIn (v m),m⟩ inter_subset_right)
    (subset_inter (connectedComponentIn_mono 0 (preimage_mono v))
      (connectedComponentIn_subset _ _))

public theorem protected_fiber (e : Cycle c d E) (disk : DiskMap ψ Z) (v : E 0 ⊆ Z)
    (miss : ∀ j, 0 < j → j < d → Disjoint Z (E j)) (n : ℕ) :
    connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' Z) 0 ∩ (((quad c)^[d])^[n]) ⁻¹' E 0 ⊆
      saturation c d (E 0) := by
  rw [protected_fiber_eq e disk v miss n]
  exact stage_subset_saturation c d (E 0) n

end
end MandelbrotArea.Periods.Renorm.Coverage
