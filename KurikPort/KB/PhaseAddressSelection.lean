module

public import KB.PhaseAddressObserver

/-!
# Selecting a regular preimage visible to the limit differential

A single offset and a single subsequence work for all larger second
offsets. The index can therefore be chosen after any extra closeness
condition. No postcritical point needs a prescribed nonzero coefficient.
-/

public section

open Set Function Metric Filter MLC
open scoped Topology

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

/-- Under the observer inverse identities, the limiting coefficients at
the accumulating reflected preimages are eventually nonzero. -/
theorem exists_observer_return_family {N M t : ℕ → ℕ} {a : ℕ → ℂ}
    {U : ℕ → ℂ → ℂ} {V q : ℂ → ℂ} {B : Set ℂ} {R : ℝ}
    (hR : 0 < R) (hpos : ∀ i, 0 < infDist (a i) (marks c (M i)))
    (hB : MarkLimit (fun i => observerMarks (marks c (M i)) (a i)) B)
    (hd : ∀ i, DifferentiableOn ℂ (U i) (ball 0 R))
    (hi : ∀ i, InjOn (U i) (ball 0 R))
    (hf : ∀ i, ∀ w ∈ ball (0 : ℂ) R,
      (f c)^[t i] (observerMap (marks c (M i)) (a i) (U i w)) =
        (diam (P.X (N i) 0) : ℂ) * w)
    (hl : TendstoLocallyUniformlyOn U V atTop (ball 0 R))
    (hvd : DifferentiableOn ℂ V (ball 0 R)) (hvi : InjOn V (ball 0 R))
    (hq : DifferentiableOn ℂ q Bᶜ)
    (hn : ∀ S : Set ℂ, IsOpen S → S.Nonempty → S ⊆ Bᶜ → ∃ z ∈ S, q z ≠ 0) :
    ∃ (j : ℕ) (φ : ℕ → ℕ) (w : ℕ → ℂ), StrictMono φ ∧
      Injective w ∧ Tendsto w atTop (𝓝 (w 0)) ∧
      (∀ k, w k ∈ ball (0 : ℂ) R ∧ V (w k) ∉ B ∧
        Tendsto (fun i => P.scaledReturn (N (φ i)) j k) atTop (𝓝 (w k)) ∧
        Tendsto (fun i => U (φ i) (P.scaledReturn (N (φ i)) j k)) atTop (𝓝 (V (w k)))) ∧
      ∀ᶠ k in atTop, q (V (w k)) ≠ 0 := by
  obtain ⟨j, φ, A, w, hφ, hA, hw, hwi, hwt, hwa⟩ := P.exists_scaledReturn_family N hR
  have hne (i : ℕ) : (observerMarks (marks c (M i)) (a i)).Nonempty := by
    by_contra! he
    have he' := infDist_zero_observerMarks (hpos i)
    rw [he, infDist_empty] at he'
    exact zero_ne_one he'
  have hl' : TendstoLocallyUniformlyOn (U ∘ φ) V atTop (ball 0 R) := by
    intro u hu z hz
    obtain ⟨s, hs, h⟩ := hl u hu z hz
    exact ⟨s, hs, hφ.tendsto_atTop.eventually h⟩
  have hv (k : ℕ) : V (w k) ∉ B :=
    markLimit_chart_avoids hA (hB.subseq hφ) (fun i => hne (φ i)) isOpen_ball
      (fun i => hd (φ i)) (fun i => hi (φ i))
      (fun i _ hz hz' => P.observer_mark_input (hf (φ i) _ hz) hz')
      hl' hvd hvi (hwa k).1 (hwa k).2.2
  refine ⟨j, φ, w, hφ, hwi, hwt, fun k => ⟨(hwa k).1, hv k, hw k, ?_⟩, ?_⟩
  · have hwt' : Tendsto (fun i => P.scaledReturn (N (φ i)) j k)
        atTop (𝓝[ball 0 R] w k) := by
      rw [isOpen_ball.nhdsWithin_eq (hwa k).1]
      exact hw k
    exact hl'.tendsto_comp (hvd.continuousOn _ (hwa k).1) (hwa k).1 hwt'
  · apply eventually_nonzero_at_accumulation (u := V ∘ w) hB.closed.isOpen_compl hq hn (hv 0)
    · exact fun k l he => hwi (hvi (hwa k).1 (hwa l).1 he)
    · exact (hvd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hwa 0).1)).tendsto.comp hwt

end MandelbrotArea.Kurik.Rate.Phases
