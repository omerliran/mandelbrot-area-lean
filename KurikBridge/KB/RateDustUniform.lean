module

public import KB.RateDustChain
public import KB.RateLimit

/-!
# Disk chains with a common length and radius bound

In the normalized coordinates of a finite return the relevant endpoints
are a critical value and its negative. They stay in a bounded set and
avoid all earlier critical values by a common positive distance. Uniform
chain bounds on the earlier marks give a single distortion budget for
continuation between the endpoints before any deeper offset is chosen.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Function
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

/-- Endpoint clearance survives convergence of the endpoint and pointwise
convergence of the distances. -/
theorem MarkLimit.le_infDist_of_tendsto {E : ℕ → Set ℂ} {A : Set ℂ}
    (h : MarkLimit E A) {u : ℕ → ℂ} {a : ℂ} (hu : Tendsto u atTop (𝓝 a))
    {d : ℝ} (hd : ∀ᶠ j in atTop, d ≤ infDist (u j) (E j)) : d ≤ infDist a A := by
  have ht : Tendsto (fun j => dist (u j) a) atTop (𝓝 0) := by
    simpa only [dist_self] using hu.dist (tendsto_const_nhds (x := a))
  have hle : d ≤ infDist a A + 0 :=
    ge_of_tendsto ((h.pointwise a).add ht)
      (hd.mono fun _ hj => hj.trans infDist_le_infDist_add_dist)
  rwa [add_zero] at hle

/-- A subsequence admits a single chain, including the same disk centers. -/
theorem exists_diskChain_subseq {E : ℕ → Set ℂ} {u v : ℕ → ℂ} {B d : ℝ}
    (hd : 0 < d) (hne : ∀ n, (E n).Nonempty) (hc : ∀ n, IsClosed (E n))
    (hchain : UniformDustChains E) (hB : ∀ n, infDist 0 (E n) ≤ B)
    (hu : ∀ n, ‖u n‖ ≤ B) (hv : ∀ n, ‖v n‖ ≤ B)
    (hdu : ∀ n, d ≤ infDist (u n) (E n)) (hdv : ∀ n, d ≤ infDist (v n) (E n)) :
    ∃ (C : DiskChain) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ᶠ n in atTop, C.Fits (E (φ n)) (u (φ n)) (v (φ n)) := by
  obtain ⟨φ, hφ, A, hA⟩ := exists_markLimit hne hc hB
  have hK := isCompact_closedBall (0 : ℂ) B
  obtain ⟨a, _, ψ, hψ, ha⟩ := hK.tendsto_subseq (x := u ∘ φ)
    (fun n => by simpa only [comp_apply, mem_closedBall, dist_zero_right] using hu (φ n))
  obtain ⟨b, _, χ, hχ, hb⟩ := hK.tendsto_subseq (x := v ∘ φ ∘ ψ)
    (fun n => by simpa only [comp_apply, mem_closedBall, dist_zero_right] using hv (φ (ψ n)))
  let σ := φ ∘ ψ ∘ χ
  have hσ : StrictMono σ := hφ.comp (hψ.comp hχ)
  have hlim : MarkLimit (E ∘ σ) A := (hA.subseq hψ).subseq hχ
  have hu' : Tendsto (u ∘ σ) atTop (𝓝 a) := ha.comp hχ.tendsto_atTop
  have hv' : Tendsto (v ∘ σ) atTop (𝓝 b) := hb
  have ha' : a ∉ A :=
    (hlim.closed.notMem_iff_infDist_pos hlim.nonempty).mpr (hd.trans_le
      (hlim.le_infDist_of_tendsto hu' (Eventually.of_forall fun n => hdu (σ n))))
  have hb' : b ∉ A :=
    (hlim.closed.notMem_iff_infDist_pos hlim.nonempty).mpr (hd.trans_le
      (hlim.le_infDist_of_tendsto hv' (Eventually.of_forall fun n => hdv (σ n))))
  have hdust := hlim.dustChains (fun n => hne (σ n)) (fun n => hc (σ n)) (hchain.comp σ)
  obtain ⟨C, _, _, hC⟩ := exists_eventually_diskChain hlim.closed hlim.nonempty hdust
    hlim.pointwise ha' hb' hu' hv'
  exact ⟨C, σ, hσ, hC⟩

/-- The critical-value offset may be fixed after selecting this bound.
Both the number of steps and the reciprocal step radius are at most N. -/
theorem exists_uniform_diskChain {E : ℕ → Set ℂ} {u v : ℕ → ℂ} {B d : ℝ}
    (hd : 0 < d) (hne : ∀ n, (E n).Nonempty) (hc : ∀ n, IsClosed (E n))
    (hchain : UniformDustChains E) (hB : ∀ n, infDist 0 (E n) ≤ B)
    (hu : ∀ n, ‖u n‖ ≤ B) (hv : ∀ n, ‖v n‖ ≤ B)
    (hdu : ∀ n, d ≤ infDist (u n) (E n)) (hdv : ∀ n, d ≤ infDist (v n) (E n)) :
    ∃ N : ℕ, ∀ i : ℕ, ∃ C : DiskChain, C.Fits (E i) (u i) (v i) ∧
      C.n ≤ N ∧ 1 ≤ (N : ℝ)*C.r := by
  by_contra hn
  push Not at hn
  choose j hj using hn
  obtain ⟨C, φ, hφ, hC⟩ :=
    exists_diskChain_subseq (E := E ∘ j) (u := u ∘ j) (v := v ∘ j)
      hd (fun n => hne (j n)) (fun n => hc (j n)) (hchain.comp j)
      (fun n => hB (j n)) (fun n => hu (j n)) (fun n => hv (j n))
      (fun n => hdu (j n)) (fun n => hdv (j n))
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / C.r)
  obtain ⟨i, hi, hN, hN'⟩ := (hC.and ((hφ.tendsto_atTop.eventually (eventually_ge_atTop C.n)).and
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop M)))).exists
  have hlo : 1 ≤ (φ i : ℝ)*C.r :=
    (div_le_iff₀ C.pos).mp (hM.le.trans (by exact_mod_cast hN'))
  exact hlo.not_gt (hj (φ i) C hi hN)

end MandelbrotArea.Kurik.Rate
