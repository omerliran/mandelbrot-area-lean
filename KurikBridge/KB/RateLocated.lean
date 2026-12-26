module

public import KB.RateViewLimit

/-!
# Locate a regular preimage with nonzero limiting coefficient
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} {P : Phases c}

def Sample.subseq (S : P.Sample) {φ : ℕ → ℕ} (hp : StrictMono φ) : P.Sample :=
  ⟨S.d ∘ φ, S.growth.comp hp, fun i => S.test (φ i), S.A, S.q, S.lim.subseq hp⟩

structure Located (P : Phases c) where
  S : P.Sample
  l : ℕ → ℕ
  t : ℕ → ℕ
  U : ℕ → ℂ → ℂ
  V : ℂ → ℂ
  j : ℕ
  k : ℕ
  w : ℂ
  level : ∀ i, l i ≤ (S.test i).n
  time : ∀ i, t i < P.p (l i)
  hol : ∀ i, DifferentiableOn ℂ (U i) (ball 0 P.inverseRadius)
  inj : ∀ i, InjOn (U i) (ball 0 P.inverseRadius)
  branch : ∀ i, ∀ z ∈ ball (0 : ℂ) P.inverseRadius,
    (MLC.f c)^[t i] (observerMap (S.test i).E (S.test i).z (U i z)) =
      (diam (P.X (l i) 0) : ℂ) * z
  tends : TendstoLocallyUniformlyOn U V atTop (ball 0 (P.inverseRadius/4))
  diff : DifferentiableOn ℂ V (ball 0 (P.inverseRadius/4))
  one : InjOn V (ball 0 (P.inverseRadius/4))
  inside : w ∈ ball (0 : ℂ) (P.inverseRadius/4)
  away : V w ∉ S.A
  target : Tendsto (fun i => P.scaledReturn (l i) j k) atTop (𝓝 w)
  nz : S.q (V w) ≠ 0

theorem Sample.locate (S : P.Sample) : Nonempty P.Located := by
  choose l t U hl ht hd hi hf hb hlo hhi using fun i => (S.test i).inverse_chart
  have hA : 0 < 1 / ((32 + P.A) * P.inverseCost) := by
    have h := P.inverseCost_pos
    have ha := P.one
    positivity
  obtain ⟨φ, V, hφ, hv, hvi, he⟩ :=
    inverse_chart_limit P.inverseRadius_pos hA hd hi hb hlo hhi
  have hR : 0 < P.inverseRadius / 4 := div_pos P.inverseRadius_pos (by norm_num)
  have hsub : ball (0 : ℂ) (P.inverseRadius / 4) ⊆ ball 0 P.inverseRadius :=
    ball_subset_ball (by linarith)
  obtain ⟨j, ψ, w, hψ, _, _, hw, hq⟩ := P.exists_observer_return_family
    (N := l ∘ φ) (M := fun i => P.p (S.test (φ i)).n)
    (t := t ∘ φ) (a := fun i => (S.test (φ i)).z) (U := U ∘ φ) (q := S.q) hR
    (fun i => (S.test (φ i)).obs.away) (S.lim.marks.subseq hφ)
    (fun i => (hd (φ i)).mono hsub) (fun i => (hi (φ i)).mono hsub)
    (fun i z hz => hf (φ i) z (hsub hz)) he hv hvi S.lim.hol S.lim.patch
  obtain ⟨k, hk⟩ := hq.exists
  obtain ⟨hin, hout, hwk, _⟩ := hw k
  refine ⟨⟨S.subseq (hφ.comp hψ), l ∘ φ ∘ ψ, t ∘ φ ∘ ψ, U ∘ φ ∘ ψ, V, j, k, w k,
    fun i => hl _, fun i => ht _, fun i => hd _, fun i => hi _, fun i => hf _,
    ?_, hv, hvi, hin, hout, hwk, hk⟩⟩
  intro u hu z hz
  obtain ⟨W, hW, hh⟩ := he u hu z hz
  exact ⟨W, hW, hψ.tendsto_atTop.eventually hh⟩

theorem locate_of_no_records (hf : ¬ P.HasRecords) : Nonempty P.Located := by
  obtain ⟨S⟩ := P.sample_of_no_records hf
  exact S.locate

end MandelbrotArea.Kurik.Rate.Phases
