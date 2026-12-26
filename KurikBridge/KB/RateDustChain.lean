module

public import KB.RateDust

/-!
# Finite disk chains joining marks outside moving dust

A path in the limiting complement supplies a finite chain of overlapping
disks. After a fixed shrink the same chain avoids the moving marked sets,
and it accommodates moving end points. The centers need not form a simple
arc. Each step can be used for local inverse continuation and Koebe bounds.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

/-- Centers are less than one step apart. We use disks of radius four steps. -/
structure DiskChain where
  r : ℝ
  n : ℕ
  z : ℕ → ℂ
  pos : 0 < r
  le_one : r ≤ 1
  step : ∀ j < n, dist (z (j + 1)) (z j) < r

/-- The first and last centers can be perturbed by up to one step. -/
def DiskChain.Fits (C : DiskChain) (E : Set ℂ) (a b : ℂ) : Prop :=
  dist a (C.z 0) < C.r ∧ dist b (C.z C.n) < C.r ∧
    ∀ j ≤ C.n, closedBall (C.z j) (4*C.r) ⊆ Eᶜ

private theorem short_chain {K : Set ℂ} (hK : IsPreconnected K)
    {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (z : ℕ → ℂ), z 0 = a ∧ z n = b ∧ (∀ j ≤ n, z j ∈ K) ∧
      (∀ j < n, dist (z (j+1)) (z j) < r) := by
  let S := fun x y : ℂ => x ∈ K ∧ y ∈ K ∧ dist y x < r
  have hs : ∀ x y, Relation.ReflTransGen S x y → Relation.ReflTransGen S y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hxy ih =>
      exact (Relation.ReflTransGen.single ⟨hxy.2.1, hxy.1, by rw [dist_comm]; exact hxy.2.2⟩).trans ih
  have hab : Relation.ReflTransGen S a b := by
    refine hK.induction₂ (Relation.ReflTransGen S) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun x y _ _ => hs x y) ha hb
    intro x hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy hyx
    exact .single ⟨hx, hy, mem_ball.mp hyx⟩
  clear hb
  induction hab with
  | refl =>
    exact ⟨0, fun _ => a, rfl, rfl, fun _ _ => ha, fun j hj => by omega⟩
  | @tail x y _ hxy ih =>
    obtain ⟨n, z, h0, hn, hm, hd⟩ := ih
    refine ⟨n+1, fun j => if j ≤ n then z j else y, by simp [h0], by simp, ?_, ?_⟩
    · intro j _
      change (if j ≤ n then z j else y) ∈ K
      split
      · exact hm j ‹_›
      · exact hxy.2.1
    · intro j hj
      by_cases h : j < n
      · simpa only [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)] using hd j h
      · have he : j = n := by omega
        subst j
        simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, hn]
        exact hxy.2.2

/-- An open complement gives a positive width around a compact path. -/
theorem exists_diskChain {E : Set ℂ} (hE : IsClosed E) (hc : DustChains E)
    {a b : ℂ} (ha : a ∉ E) (hb : b ∉ E) :
    ∃ C : DiskChain, C.z 0 = a ∧ C.z C.n = b ∧
      ∀ j ≤ C.n, closedBall (C.z j) (8*C.r) ⊆ Eᶜ := by
  obtain ⟨γ, hγ⟩ := (isPathConnected_compl_of_chains hE hc).joinedIn a ha b hb
  have hsub : range γ ⊆ Eᶜ := by
    rintro _ ⟨t, rfl⟩
    exact hγ t
  have hK := isCompact_range γ.continuous
  obtain ⟨δ, hδ, ht⟩ := hK.exists_cthickening_subset_open hE.isOpen_compl hsub
  let r := min 1 (δ / 8)
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hrδ : 8*r ≤ δ := by linarith [show r ≤ δ / 8 from min_le_right _ _]
  obtain ⟨n, z, h0, hn, hm, hd⟩ :=
    short_chain (isConnected_range γ.continuous).isPreconnected
      (show a ∈ range γ from ⟨0, γ.source⟩) (show b ∈ range γ from ⟨1, γ.target⟩) hr
  refine ⟨⟨r, n, z, hr, min_le_left _ _, hd⟩, h0, hn, ?_⟩
  intro j hj
  exact (closedBall_subset_cthickening (hm j hj) _).trans
    ((cthickening_mono hrδ _).trans ht)

/-- Pointwise convergence of the distance functions is enough. There are
only finitely many centers to check, and each has twice the needed clearance. -/
theorem exists_eventually_diskChain {ι : Type*} {l : Filter ι}
    {E : ι → Set ℂ} {F : Set ℂ} (hF : IsClosed F) (hne : F.Nonempty) (hc : DustChains F)
    (hl : ∀ z, Tendsto (fun i => infDist z (E i)) l (𝓝 (infDist z F)))
    {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F)
    {u v : ι → ℂ} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    ∃ C : DiskChain, C.z 0 = a ∧ C.z C.n = b ∧ ∀ᶠ i in l, C.Fits (E i) (u i) (v i) := by
  obtain ⟨C, h0, hn, hs⟩ := exists_diskChain hF hc ha hb
  have hgood : ∀ᶠ i in l, ∀ j ∈ Iic C.n, 4*C.r < infDist (C.z j) (E i) := by
    refine (eventually_all_finite (finite_Iic C.n)).mpr ?_
    intro j hj
    have hmin : 8*C.r ≤ infDist (C.z j) F := by
      refine (le_infDist hne).mpr ?_
      intro w hw
      refine le_of_not_gt fun hd => hs j hj ?_ hw
      rw [mem_closedBall, dist_comm]
      exact hd.le
    exact (hl (C.z j)).eventually (Ioi_mem_nhds (by linarith [C.pos]))
  refine ⟨C, h0, hn, ?_⟩
  filter_upwards [hgood, tendsto_nhds.mp hu C.r C.pos, tendsto_nhds.mp hv C.r C.pos]
    with i h hh hk
  refine ⟨h0.symm ▸ hh, hn.symm ▸ hk, ?_⟩
  intro j hj w hw he
  have hdist := infDist_le_dist_of_mem (x := C.z j) he
  rw [dist_comm] at hdist
  exact (h j hj).not_ge (hdist.trans (mem_closedBall.mp hw))

end MandelbrotArea.Kurik.Rate
