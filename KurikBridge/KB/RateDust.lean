module

public import MLC.MilSJ

/-!
# Planar nonseparation by dust

For a closed set with arbitrarily small chain classes, separate a large
compact part into finitely many relatively clopen pieces. The two test
points can be joined off each piece outside a disk. Janiszewski's theorem
combines these joins. Including an exterior closed set keeps the relevant
component bounded even for unbounded dust.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

/-- At each positive scale sufficiently short chains have small diameter. -/
def DustChains (E : Set ℂ) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ r : ℝ, 0 < r ∧ ∀ x ∈ E, ∀ y ∈ E,
    Relation.ReflTransGen (fun u v : ℂ => u ∈ E ∧ v ∈ E ∧ dist u v < r) x y → dist x y ≤ s

/-- A division preserved by each short step gives closed parts. -/
private theorem closed_part {F T : Set ℂ} (hF : IsClosed F) {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ F, ∀ y ∈ F, dist x y < r → y ∈ T → x ∈ T) :
    IsClosed (F ∩ T) := by
  refine isClosed_of_closure_subset ?_
  intro x hx
  have hxF : x ∈ F := closure_minimal inter_subset_left hF hx
  obtain ⟨y, hy, hxy⟩ := mem_closure_iff.mp hx r hr
  exact ⟨hxF, h x hxF y hy.1 hxy hy.2⟩

/-- Remove the chain class at one center and apply Janiszewski to add it back.
The external closed obstacle keeps the component bounded throughout the induction. -/
private theorem join_off_finite_cover {E : Set ℂ} {r s R : ℝ} {a b : ℂ}
    (hr : 0 < r) (hs : 0 < s)
    (hc : ∀ x ∈ E, ∀ y ∈ E,
      Relation.ReflTransGen (fun u v : ℂ => u ∈ E ∧ v ∈ E ∧ dist u v < r) x y → dist x y ≤ s)
    (ha : a ∈ closedBall (0 : ℂ) R) (hb : b ∈ closedBall (0 : ℂ) R)
    (haE : ∀ z ∈ E, s < dist a z) (hbE : ∀ z ∈ E, s < dist b z)
    {I : Set ℂ} (hI : I.Finite) (hi : I ⊆ closedBall 0 R ∩ E)
    {F : Set ℂ} (hF : IsClosed F) (hFE : F ⊆ E)
    (hcover : ∀ z ∈ F, z ∈ closedBall (0 : ℂ) R → ∃ i ∈ I, dist z i < r) :
    b ∈ connectedComponentIn (F ∪ (ball (0 : ℂ) (R+s+1))ᶜ)ᶜ a := by
  let O := (ball (0 : ℂ) (R+s+1))ᶜ
  change b ∈ connectedComponentIn (F ∪ O)ᶜ a
  induction I, hI using Set.Finite.induction_on generalizing F with
  | empty =>
    have hsub : closedBall (0 : ℂ) R ⊆ (F ∪ O)ᶜ := by
      intro z hz hn
      rcases hn with hzF | hzO
      · obtain ⟨i, hi', _⟩ := hcover z hzF hz
        exact hi'
      · exact hzO (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))
    exact (convex_closedBall (0 : ℂ) R).isPreconnected.subset_connectedComponentIn ha hsub hb
  | @insert i I _ _ ih =>
    have hi' := hi (mem_insert i I)
    let T := {z | Relation.ReflTransGen
      (fun u v : ℂ => u ∈ E ∧ v ∈ E ∧ dist u v < r) i z}
    have hstep (x : ℂ) (hx : x ∈ F) (y : ℂ) (hy : y ∈ F)
        (hxy : dist x y < r) (hT : x ∈ T) : y ∈ T :=
      Relation.ReflTransGen.tail hT ⟨hFE hx, hFE hy, hxy⟩
    have hA : IsClosed (F ∩ T) :=
      closed_part hF hr fun x hx y hy hxy => hstep y hy x hx ((dist_comm x y) ▸ hxy)
    have hD : IsClosed (F ∩ Tᶜ) :=
      closed_part hF hr fun x hx y hy hxy hny htx => hny (hstep x hx y hy hxy htx)
    have hrest : b ∈ connectedComponentIn ((F ∩ Tᶜ) ∪ O)ᶜ a := by
      refine ih (fun j hj => hi (mem_insert_of_mem i hj)) hD (fun _ hz => hFE hz.1) ?_
      intro z hz hR
      obtain ⟨j, hj, hd⟩ := hcover z hz.1 hR
      rcases mem_insert_iff.mp hj with rfl | hj
      · exact False.elim (hz.2 (Relation.ReflTransGen.single
          ⟨hi'.2, hFE hz.1, by rwa [dist_comm]⟩))
      · exact ⟨j, hj, hd⟩
    have hinside : F ∩ T ⊆ closedBall i s := by
      intro z hz
      rw [mem_closedBall, dist_comm]
      exact hc i hi'.2 z (hFE hz.1) hz.2
    have hsep : Disjoint (F ∩ T) ((F ∩ Tᶜ) ∪ O) := by
      refine disjoint_left.mpr ?_
      intro z hz hzo
      rcases hzo with hd | ho
      · exact hd.2 hz.2
      · apply ho
        rw [mem_ball]
        have hz' := mem_closedBall.mp (hinside hz)
        have hi'' := mem_closedBall.mp hi'.1
        linarith [dist_triangle z i 0]
    have hu : F ∩ T ∪ ((F ∩ Tᶜ) ∪ O) = F ∪ O := by
      ext z
      simp only [mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    have haO : a ∈ ((F ∩ Tᶜ) ∪ O)ᶜ := by
      intro ham
      rcases ham with hd | ho
      · exact (lt_irrefl s) ((haE a (hFE hd.1)).trans_le (by rw [dist_self]; exact hs.le))
      · exact ho (mem_ball.mpr ((mem_closedBall.mp ha).trans_lt (by linarith)))
    have hfirst : Disjoint (closedBall i s)ᶜ (F ∩ T) :=
      disjoint_left.mpr fun _ hx h => hx (hinside h)
    have hsecond :
        Disjoint (connectedComponentIn ((F ∩ Tᶜ) ∪ O)ᶜ a) ((F ∩ Tᶜ) ∪ O) :=
      disjoint_left.mpr fun _ hx h => connectedComponentIn_subset _ _ hx h
    rw [← hu]
    refine MLC.MilS.jan_closed hA (hD.union isOpen_ball.isClosed_compl)
      (by rw [disjoint_iff_inter_eq_empty.mp hsep]; exact isPreconnected_empty)
      (MLC.Sides.compl_closedBall i s).isPreconnected isPreconnected_connectedComponentIn
      hfirst hsecond (fun h => (haE i hi'.2).not_ge (mem_closedBall.mp h))
      (fun h => (hbE i hi'.2).not_ge (mem_closedBall.mp h))
      (mem_connectedComponentIn haO) hrest ?_
    rw [hu]
    refine (isBounded_ball (x := (0 : ℂ)) (r := R+s+1)).subset ?_
    intro z hz
    exact not_not.mp fun h => connectedComponentIn_subset _ _ hz (Or.inr h)

/-- Short-chain control excludes nontrivial connected subsets. -/
theorem DustChains.isTotallyDisconnected {E : Set ℂ} (hc : DustChains E) (hE : IsClosed E) :
    IsTotallyDisconnected E := by
  intro C hCE hC x hx y hy
  by_contra hne
  have hd := dist_pos.mpr hne
  obtain ⟨r, hr, hstep⟩ := hc (dist x y / 2) (half_pos hd)
  let T := {z | Relation.ReflTransGen
    (fun u v : ℂ => u ∈ E ∧ v ∈ E ∧ dist u v < r) x z}
  have hop (z : ℂ) (hz : z ∈ E) (w : ℂ) (hw : w ∈ E)
      (hzw : dist z w < r) (hT : z ∈ T) : w ∈ T :=
    Relation.ReflTransGen.tail hT ⟨hz, hw, hzw⟩
  have hA : IsClosed (E ∩ T) :=
    closed_part hE hr fun z hz w hw hzw => hop w hw z hz ((dist_comm z w) ▸ hzw)
  have hD : IsClosed (E ∩ Tᶜ) :=
    closed_part hE hr fun z hz w hw hzw hn ht => hn (hop z hz w hw hzw ht)
  have hcov : C ⊆ E ∩ T ∪ E ∩ Tᶜ := by
    intro z hz
    by_cases ht : z ∈ T
    · exact Or.inl ⟨hCE hz, ht⟩
    · exact Or.inr ⟨hCE hz, ht⟩
  have hsep : C ∩ (E ∩ T ∩ (E ∩ Tᶜ)) = ∅ := by
    exact eq_empty_of_forall_notMem fun z hz => hz.2.2.2 hz.2.1.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC _ _ hA hD hcov hsep with h | h
  · exact (half_lt_self hd).not_ge (hstep x (hCE hx) y (hCE hy) (h hy).2)
  · exact (h hx).2 Relation.ReflTransGen.refl

/-- Given two points outside the dust, they lie in the same component of
its complement. Only a finite net inside a ball through both points is needed. -/
theorem DustChains.mem_component {E : Set ℂ} (hc : DustChains E) (hE : IsClosed E)
    {a b : ℂ} (ha : a ∉ E) (hb : b ∉ E) :
    b ∈ connectedComponentIn Eᶜ a := by
  obtain ⟨r₁, h₁, h₁'⟩ := isOpen_iff.mp hE.isOpen_compl a ha
  obtain ⟨r₂, h₂, h₂'⟩ := isOpen_iff.mp hE.isOpen_compl b hb
  let s := min r₁ r₂ / 2
  have hs : 0 < s := half_pos (lt_min h₁ h₂)
  have haE : ∀ z ∈ E, s < dist a z := by
    intro z hz
    have hh : r₁ ≤ dist z a := le_of_not_gt fun hd => h₁' (mem_ball.mpr hd) hz
    rw [dist_comm]
    exact ((half_lt_self (lt_min h₁ h₂)).trans_le (min_le_left _ _)).trans_le hh
  have hbE : ∀ z ∈ E, s < dist b z := by
    intro z hz
    have hh : r₂ ≤ dist z b := le_of_not_gt fun hd => h₂' (mem_ball.mpr hd) hz
    rw [dist_comm]
    exact ((half_lt_self (lt_min h₁ h₂)).trans_le (min_le_right _ _)).trans_le hh
  obtain ⟨r, hr, hstep⟩ := hc s hs
  let R := max (dist a 0) (dist b 0)
  have haR : a ∈ closedBall (0 : ℂ) R := mem_closedBall.mpr (le_max_left _ _)
  have hbR : b ∈ closedBall (0 : ℂ) R := mem_closedBall.mpr (le_max_right _ _)
  obtain ⟨I, hi, hI, hcov⟩ := ((isCompact_closedBall (0 : ℂ) R).inter_right hE).finite_cover_balls hr
  refine connectedComponentIn_mono a (compl_subset_compl.mpr subset_union_left)
    (join_off_finite_cover hr hs hstep haR hbR haE hbE hI hi hE Subset.rfl ?_)
  intro z hz hzR
  obtain ⟨i, hi', hzi⟩ := mem_iUnion₂.mp (hcov ⟨hzR, hz⟩)
  exact ⟨i, hi', mem_ball.mp hzi⟩

/-- A closed set with small chain classes does not disconnect the plane. -/
theorem isConnected_compl_of_chains {E : Set ℂ} (hE : IsClosed E) (hc : DustChains E) :
    IsConnected Eᶜ := by
  constructor
  · refine nonempty_compl.mpr ?_
    rintro rfl
    have h := hc.isTotallyDisconnected hE univ Subset.rfl isPreconnected_univ
    exact zero_ne_one (h (mem_univ (0 : ℂ)) (mem_univ 1))
  · refine isPreconnected_of_forall_pair ?_
    intro a ha b hb
    exact ⟨_, connectedComponentIn_subset _ a, mem_connectedComponentIn ha,
      hc.mem_component hE ha hb, isPreconnected_connectedComponentIn⟩

/-- The connecting path can be taken in the open complement. -/
theorem isPathConnected_compl_of_chains {E : Set ℂ} (hE : IsClosed E) (hc : DustChains E) :
    IsPathConnected Eᶜ :=
  hE.isOpen_compl.isConnected_iff_isPathConnected.mp (isConnected_compl_of_chains hE hc)

end MandelbrotArea.Kurik.Rate
