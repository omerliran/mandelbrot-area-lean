module

public import KB.RateComposition

/-!
# A regular landing over zero with nonzero limiting pullback

The chosen inverse is measured in the observer coordinate at its
input and in central diameter units at its output. Its time costs
at most twice the period of a boundedly deeper phase.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} {P : Phases c}

structure Landing (P : Phases c) where
  S : P.Sample
  m : ℕ → ℕ
  t : ℕ → ℕ
  depth : ℕ
  r : ℝ
  W : ℕ → ℂ → ℂ
  V : ℂ → ℂ
  pos : 0 < r
  level : ∀ i, m i ≤ (S.test i).n + depth
  time : ∀ i, t i ≤ 2 * P.p (m i)
  hol : ∀ i, DifferentiableOn ℂ (W i) (ball 0 r)
  inj : ∀ i, InjOn (W i) (ball 0 r)
  branch : ∀ i, ∀ z ∈ ball (0 : ℂ) r,
    (MLC.f c)^[t i] (observerMap (S.test i).E (S.test i).z (W i z)) =
      (diam (P.X (m i) 0) : ℂ) * z
  tends : TendstoLocallyUniformlyOn W V atTop (ball 0 r)
  diff : DifferentiableOn ℂ V (ball 0 r)
  one : InjOn V (ball 0 r)
  away : V 0 ∉ S.A
  nz : S.q (V 0) ≠ 0

theorem Located.landing (H : P.Located) : Nonempty P.Landing := by
  choose G hd hi h0 hf hlo hhi using fun i => P.reflected_chart (H.l i) H.j H.k
  have hA := zero_lt_one.trans_le P.one
  have hC := P.inverseCost_pos
  have hG : Tendsto (fun i => G i 0) atTop (𝓝 H.w) :=
    H.target.congr (fun i => (h0 i).symm)
  obtain ⟨r, φ, V, hr, hR, hp, hm, hv, hvd, hvi, ht⟩ :=
    composition_limit P.inverseRadius_pos (by positivity : 0 <
      1 / (P.A ^ offset H.j H.k * P.inverseCost)) hC hd hi hlo hhi
      H.inside hG H.hol H.inj H.tends H.diff H.one
  let d := offset H.j H.k
  let m := fun i => H.l (φ i) + d
  let t := fun i => P.returnTime (H.l (φ i)) H.j H.k + H.t (φ i)
  have sub : ball (0 : ℂ) r ⊆ ball 0 P.inverseRadius := ball_subset_ball hR
  refine ⟨⟨H.S.subseq hp, m, t, d, r, fun i => H.U (φ i) ∘ G (φ i), V, hr,
    fun i => Nat.add_le_add_right (H.level (φ i)) d, ?_,
    fun i => (H.hol _).comp ((hd _).mono sub) (hm i),
    fun i => (H.inj _).comp ((hi _).mono sub) (hm i),
    ?_, ht, hvd, hvi, ?_, ?_⟩⟩
  · intro i
    have h₁ : P.returnTime (H.l (φ i)) H.j H.k < P.p (m i) := P.returnTime_short _ _ _
    have h₂ : H.t (φ i) < P.p (m i) := (H.time _).trans_le
      ((strictMono_nat_of_lt_succ P.lt).monotone (Nat.le_add_right _ _))
    unfold t
    omega
  · intro i z hz
    change (MLC.f c)^[t i] (observerMap (H.S.test (φ i)).E (H.S.test (φ i)).z
      (H.U (φ i) (G (φ i) z))) = _
    unfold t
    rw [iterate_add_apply, H.branch _ _ (hm i hz)]
    exact hf _ z (sub hz)
  · rw [hv]
    exact H.away
  · rw [hv]
    exact H.nz

theorem landing_of_no_records (hf : ¬ P.HasRecords) : Nonempty P.Landing := by
  obtain ⟨H⟩ := locate_of_no_records hf
  exact H.landing

end MandelbrotArea.Kurik.Rate.Phases
