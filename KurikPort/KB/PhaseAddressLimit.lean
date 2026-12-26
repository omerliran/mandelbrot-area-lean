module

public import KB.PhaseAddressScale
public import KB.RateLimit

/-!
# Simultaneous limiting family of reflected preimages

Any sequence of starting levels admits a subsequence with distinct
limiting preimages accumulating in an arbitrarily small central disk.
There is one positive clearance from the limiting postcritical set,
including at the accumulation point.
-/

public section

open Set Function Metric Filter
open scoped Topology

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c) {N : ℕ → ℕ} {j : ℕ} {w : ℕ → ℂ} {A : Set ℂ}

theorem exists_scaledPost_limit (N : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : Set ℂ, MarkLimit (P.scaledPost ∘ N ∘ φ) A := by
  exact exists_markLimit (E := P.scaledPost ∘ N) (B := 0)
    (fun i => ⟨0, P.scaledPost_zero (N i)⟩) (fun i => (P.scaledPost_compact (N i)).isClosed)
    (fun i => (infDist_zero_of_mem (P.scaledPost_zero (N i))).le)

theorem exists_scaledReturn_subseq (N : ℕ → ℕ) (j : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℕ → ℂ, ∀ k,
      Tendsto (fun i => P.scaledReturn (N (φ i)) j k) atTop (𝓝 (w k)) := by
  let K : Set (ℕ → ℂ) := Set.pi univ fun _ => closedBall 0 1
  have hc : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hm (i : ℕ) : P.scaledReturn (N i) j ∈ K := by
    intro k _
    rw [mem_closedBall_zero_iff]
    simpa only [pow_zero] using P.scaledReturn_norm (q := 0) (j := j) (by simp) (N i) k
  obtain ⟨w, _, φ, hφ, hw⟩ := hc.tendsto_subseq hm
  exact ⟨φ, hφ, w, tendsto_pi_nhds.mp hw⟩

theorem scaledReturn_limit_injective
    (hw : ∀ k, Tendsto (fun i => P.scaledReturn (N i) j k) atTop (𝓝 (w k))) :
    Injective w := by
  have hne (k l : ℕ) (hkl : k < l) : w k ≠ w l := by
    obtain ⟨η, hη, h⟩ := P.scaledReturn_pair_sep j hkl
    exact dist_pos.mp (hη.trans_le (ge_of_tendsto' ((hw k).dist (hw l)) (fun i => h (N i))))
  intro k l he
  rcases lt_trichotomy k l with h | h | h
  · exact False.elim (hne k l h he)
  · exact h
  · exact False.elim (hne l k h he.symm)

theorem scaledReturn_limit_accumulates
    (hw : ∀ k, Tendsto (fun i => P.scaledReturn (N i) j k) atTop (𝓝 (w k))) :
    Tendsto w atTop (𝓝 (w 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hε (show (1/2 : ℝ) < 1 by norm_num)
  refine ⟨q * P.h, fun k hk => lt_of_le_of_lt ?_ hq⟩
  exact le_of_tendsto' ((hw k).dist (hw 0)) (fun i => P.scaledReturn_close hk (N i) j)

theorem scaledReturn_limit_clearance (hA : MarkLimit (P.scaledPost ∘ N) A)
    (hw : ∀ k, Tendsto (fun i => P.scaledReturn (N i) j k) atTop (𝓝 (w k))) (k : ℕ) :
    P.returnClearance j ≤ infDist (w k) A := by
  have hzero : Tendsto (fun i => dist (P.scaledReturn (N i) j k) (w k)) atTop (𝓝 0) := by
    simpa only [dist_self] using (hw k).dist (tendsto_const_nhds (x := w k))
  have h := (hA.pointwise (w k)).add hzero
  rw [add_zero] at h
  refine ge_of_tendsto' h (fun i => ?_)
  have hle : P.returnClearance j ≤ infDist (P.scaledReturn (N i) j k) (P.scaledPost (N i)) :=
    (le_infDist ⟨0, P.scaledPost_zero _⟩).mpr fun _ hz => P.scaledReturn_clearance _ _ _ hz
  exact hle.trans infDist_le_infDist_add_dist

/-- Select a single offset and a single subsequence for the entire family.
Index zero is the accumulation point. -/
theorem exists_scaledReturn_family (N : ℕ → ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ (j : ℕ) (φ : ℕ → ℕ) (A : Set ℂ) (w : ℕ → ℂ), StrictMono φ ∧
      MarkLimit (P.scaledPost ∘ N ∘ φ) A ∧
      (∀ k, Tendsto (fun i => P.scaledReturn (N (φ i)) j k) atTop (𝓝 (w k))) ∧
      Injective w ∧ Tendsto w atTop (𝓝 (w 0)) ∧
      ∀ k, w k ∈ ball (0 : ℂ) R ∧ P.returnClearance j ≤ infDist (w k) A ∧ w k ∉ A := by
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hR (show (1/2 : ℝ) < 1 by norm_num)
  let j := q * P.h
  obtain ⟨φ, hφ, A, hA⟩ := P.exists_scaledPost_limit N
  obtain ⟨ψ, hψ, w, hw⟩ := P.exists_scaledReturn_subseq (N ∘ φ) j
  have hlim : MarkLimit (P.scaledPost ∘ N ∘ (φ ∘ ψ)) A := hA.subseq hψ
  have ht (k : ℕ) : Tendsto (fun i => P.scaledReturn ((N ∘ φ ∘ ψ) i) j k) atTop (𝓝 (w k)) :=
    hw k
  refine ⟨j, φ ∘ ψ, A, w, hφ.comp hψ, hlim, ht, P.scaledReturn_limit_injective ht,
    P.scaledReturn_limit_accumulates ht, fun k => ?_⟩
  have hdist := P.scaledReturn_limit_clearance hlim ht k
  refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt ?_ hq), hdist,
    (hlim.closed.notMem_iff_infDist_pos hlim.nonempty).mpr
      ((P.returnClearance_pos j).trans_le hdist)⟩
  exact le_of_tendsto' (ht k).norm (fun i => P.scaledReturn_norm (q := q) le_rfl _ _)

end MandelbrotArea.Kurik.Rate.Phases
