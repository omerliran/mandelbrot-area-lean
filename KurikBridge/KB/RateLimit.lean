module

public import KB.RateObserver
public import KB.RateDust
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Limits of distance functions of moving marks

Distance functions are 1-Lipschitz. An upper bound at the origin gives
compactness on compact subsets of the plane. A nearest point for each
fixed test point stays bounded, so a further subsequence of nearest
points realizes the limit value at a zero of the limiting function.
This identifies the limit function as distance to its zero set.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Kurik.Rate

/-- Local convergence of closed sets via their distance functions. -/
structure MarkLimit (E : ℕ → Set ℂ) (A : Set ℂ) : Prop where
  nonempty : A.Nonempty
  closed : IsClosed A
  uniform (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n w => infDist w (E n)) (fun w => infDist w A) atTop K

theorem MarkLimit.pointwise {E : ℕ → Set ℂ} {A : Set ℂ} (h : MarkLimit E A) (w : ℂ) :
    Tendsto (fun n => infDist w (E n)) atTop (𝓝 (infDist w A)) :=
  (h.uniform {w} isCompact_singleton).tendsto_at (mem_singleton w)

/-- A pointwise limit of distance functions is itself a distance function.
The nearest points used here may depend on the test point. -/
private theorem identify_limit {E : ℕ → Set ℂ} {B : ℝ} (hne : ∀ n, (E n).Nonempty)
    (hc : ∀ n, IsClosed (E n)) (hb : ∀ n, infDist 0 (E n) ≤ B)
    (d : C(ℂ, ℝ)) (hl : ∀ w, Tendsto (fun n => infDist w (E n)) atTop (𝓝 (d w))) :
    ∃ A : Set ℂ, A.Nonempty ∧ IsClosed A ∧ ∀ w, d w = infDist w A := by
  let A := {w | d w = 0}
  have hnear (x : ℂ) : ∃ y ∈ A, d x = dist x y := by
    choose y hy he using fun n => (hc n).exists_infDist_eq_dist (hne n) x
    have hyb (n : ℕ) : y n ∈ closedBall x (B + dist x 0) := by
      rw [mem_closedBall, dist_comm, ← he n]
      exact infDist_le_infDist_add_dist.trans (add_le_add_left (hb n) _)
    obtain ⟨a, _, φ, hφ, ht⟩ := (isCompact_closedBall x _).tendsto_subseq hyb
    have ha := (hl a).comp hφ.tendsto_atTop
    have hzero : Tendsto (fun n => dist a (y (φ n))) atTop (𝓝 0) := by
      simpa only [dist_self, comp_apply] using
        (tendsto_const_nhds (x := a)).dist ht
    have hle : d a ≤ 0 := le_of_tendsto_of_tendsto' ha hzero
      (fun n => infDist_le_dist_of_mem (hy (φ n)))
    have hge : 0 ≤ d a := ge_of_tendsto' ha (fun _ => infDist_nonneg)
    refine ⟨a, le_antisymm hle hge, tendsto_nhds_unique ((hl x).comp hφ.tendsto_atTop) ?_⟩
    exact ((tendsto_const_nhds (x := x)).dist ht).congr'
      (Eventually.of_forall fun n => (he (φ n)).symm)
  obtain ⟨a, ha, _⟩ := hnear 0
  have hA : A.Nonempty := ⟨a, ha⟩
  refine ⟨A, hA, isClosed_eq d.continuous continuous_const, fun w => le_antisymm ?_ ?_⟩
  · apply (le_infDist hA).mpr
    intro y hy
    have he : d y = 0 := hy
    have h : d w ≤ d y + dist w y :=
      le_of_tendsto_of_tendsto' (hl w) ((hl y).add_const (dist w y))
        (fun _ => infDist_le_infDist_add_dist)
    rwa [he, zero_add] at h
  · obtain ⟨y, hy, he⟩ := hnear w
    exact (infDist_le_dist_of_mem hy).trans_eq he.symm

/-- Simultaneous extraction on all compact subsets. No bound on the
diameter, cardinality or number of marks in a disk is required. -/
theorem exists_markLimit {E : ℕ → Set ℂ} {B : ℝ} (hne : ∀ n, (E n).Nonempty)
    (hc : ∀ n, IsClosed (E n)) (hb : ∀ n, infDist 0 (E n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : Set ℂ, MarkLimit (E ∘ φ) A := by
  let F : ℕ → C(ℂ, ℝ) := fun n => ⟨(infDist · (E n)), continuous_infDist_pt _⟩
  have h := TauCeti.isCompact_setOf_lipschitzWith_apply_mem 1 (0 : ℂ)
    (isCompact_Icc (a := (0 : ℝ)) (b := B))
  have hm (n : ℕ) : LipschitzWith 1 (F n) ∧ F n 0 ∈ Icc (0 : ℝ) B :=
    ⟨lipschitz_infDist_pt (E n), infDist_nonneg, hb n⟩
  obtain ⟨d, _, φ, hφ, ht⟩ := h.tendsto_subseq (x := F) hm
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht
  have hl (w : ℂ) : Tendsto (fun n => infDist w (E (φ n))) atTop (𝓝 (d w)) :=
    (hu {w} isCompact_singleton).tendsto_at (mem_singleton w)
  obtain ⟨A, ha, hca, he⟩ := identify_limit (E := E ∘ φ) (fun n => hne (φ n))
    (fun n => hc (φ n)) (fun n => hb (φ n)) d hl
  refine ⟨φ, hφ, A, ha, hca, fun K hK => ?_⟩
  rw [show (fun w => infDist w A) = (d : ℂ → ℝ) from (funext he).symm]
  exact hu K hK

theorem exists_infDist_limit {E : ℕ → Set ℂ} {B : ℝ} (hne : ∀ n, (E n).Nonempty)
    (hc : ∀ n, IsClosed (E n)) (hb : ∀ n, infDist 0 (E n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : Set ℂ, A.Nonempty ∧ IsClosed A ∧
      ∀ w : ℂ, Tendsto (fun n => infDist w (E (φ n))) atTop (𝓝 (infDist w A)) := by
  obtain ⟨φ, hφ, A, hA⟩ := exists_markLimit hne hc hb
  exact ⟨φ, hφ, A, hA.nonempty, hA.closed, hA.pointwise⟩

theorem MarkLimit.subseq {E : ℕ → Set ℂ} {A : Set ℂ} (h : MarkLimit E A)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : MarkLimit (E ∘ φ) A := by
  refine ⟨h.nonempty, h.closed, fun K hK => tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  exact hφ.tendsto_atTop.eventually ((tendstoUniformlyOn_iff.mp (h.uniform K hK)) ε hε)

/-- A limit of marks belongs to the limiting set. -/
theorem MarkLimit.mem_of_tendsto {E : ℕ → Set ℂ} {A : Set ℂ} (h : MarkLimit E A)
    {u : ℕ → ℂ} {w : ℂ} (ht : Tendsto u atTop (𝓝 w)) (hu : ∀ᶠ n in atTop, u n ∈ E n) :
    w ∈ A := by
  have hz : Tendsto (fun n => dist w (u n)) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds (x := w)).dist ht
  have hle := le_of_tendsto_of_tendsto (h.pointwise w) hz
    (hu.mono fun _ hn => infDist_le_dist_of_mem hn)
  exact of_not_not fun hn => ((h.closed.notMem_iff_infDist_pos h.nonempty).mp hn).not_ge hle

/-- A compact subset of the limiting complement is eventually free of marks. -/
theorem MarkLimit.eventually_disjoint {E : ℕ → Set ℂ} {A K : Set ℂ} (h : MarkLimit E A)
    (hK : IsCompact K) (hd : Disjoint K A) : ∀ᶠ n in atTop, Disjoint K (E n) := by
  rcases K.eq_empty_or_nonempty with he | hn
  · simp [he]
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hn (continuous_infDist_pt A).continuousOn
  have hp := (h.closed.notMem_iff_infDist_pos h.nonempty).mp (Set.disjoint_left.mp hd hw)
  filter_upwards [tendstoUniformlyOn_iff.mp (h.uniform K hK) _ hp] with n hi
  refine Set.disjoint_left.mpr fun x hx hxe => ?_
  have hlt := hi x hx
  rw [infDist_zero_of_mem hxe, dist_zero_right, Real.norm_of_nonneg infDist_nonneg] at hlt
  exact (hmin hx).not_gt hlt

/-- A single jump bound at each scale, independent of the index. -/
def UniformDustChains (E : ℕ → Set ℂ) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∀ x ∈ E n, ∀ y ∈ E n,
    Relation.ReflTransGen (fun u v : ℂ => u ∈ E n ∧ v ∈ E n ∧ dist u v < r) x y → dist x y ≤ s

theorem UniformDustChains.comp {E : ℕ → Set ℂ} (h : UniformDustChains E)
    (φ : ℕ → ℕ) : UniformDustChains (E ∘ φ) := by
  intro s hs
  obtain ⟨r, hr, hstep⟩ := h s hs
  exact ⟨r, hr, fun n => hstep (φ n)⟩

/-- Lift a fixed finite chain with strict jumps. The approximating points
may be chosen once for all chains. -/
private theorem lift_chain {E : ℕ → Set ℂ} {A : Set ℂ} {r : ℝ}
    {p : ℂ → ℕ → ℂ} (hp : ∀ x n, p x n ∈ E n)
    (ht : ∀ x ∈ A, Tendsto (p x) atTop (𝓝 x)) {x y : ℂ}
    (h : Relation.ReflTransGen (fun u v : ℂ => u ∈ A ∧ v ∈ A ∧ dist u v < r) x y) :
    ∀ᶠ n in atTop, Relation.ReflTransGen
      (fun u v : ℂ => u ∈ E n ∧ v ∈ E n ∧ dist u v < r) (p x n) (p y n) := by
  induction h with
  | refl => exact Eventually.of_forall fun _ => .refl
  | @tail b c _ hbc ih =>
    have hdist := (ht b hbc.1).dist (ht c hbc.2.1)
    filter_upwards [ih, hdist.eventually_lt_const hbc.2.2] with n hn hlt
    exact hn.tail ⟨hp b n, hp c n, hlt⟩

/-- The uniform chain property passes to the limit without shrinking the
allowed jump or increasing the endpoint bound. -/
theorem dustChains_of_limit {E : ℕ → Set ℂ} {A : Set ℂ}
    (hne : ∀ n, (E n).Nonempty) (hc : ∀ n, IsClosed (E n))
    (hl : ∀ w, Tendsto (fun n => infDist w (E n)) atTop (𝓝 (infDist w A)))
    (hchain : UniformDustChains E) : DustChains A := by
  choose p hp he using fun (x : ℂ) (n : ℕ) => (hc n).exists_infDist_eq_dist (hne n) x
  have ht (x : ℂ) (hx : x ∈ A) : Tendsto (p x) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h := hl x
    rw [infDist_zero_of_mem hx] at h
    exact h.congr' (Eventually.of_forall fun n => (he x n).trans (dist_comm _ _))
  intro s hs
  obtain ⟨r, hr, hb⟩ := hchain s hs
  refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
  apply le_of_tendsto ((ht x hx).dist (ht y hy))
  exact (lift_chain hp ht hxy).mono fun n hn => hb n _ (hp x n) _ (hp y n) hn

theorem MarkLimit.dustChains {E : ℕ → Set ℂ} {A : Set ℂ} (h : MarkLimit E A)
    (hne : ∀ n, (E n).Nonempty) (hc : ∀ n, IsClosed (E n))
    (hchain : UniformDustChains E) : DustChains A :=
  dustChains_of_limit hne hc h.pointwise hchain

/-- The limiting complement is path connected, even when the marks and
their limit occupy unbounded parts of the plane. -/
theorem MarkLimit.isPathConnected_compl {E : ℕ → Set ℂ} {A : Set ℂ} (h : MarkLimit E A)
    (hne : ∀ n, (E n).Nonempty) (hc : ∀ n, IsClosed (E n))
    (hchain : UniformDustChains E) : IsPathConnected Aᶜ :=
  isPathConnected_compl_of_chains h.closed (h.dustChains hne hc hchain)

end MandelbrotArea.Kurik.Rate
