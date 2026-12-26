module

public import KB.BackCenter
public import KB.BackGrid

/-!
# Alignment at a surviving center

Whenever a bounded number of blocks loses half the continuation
radius, the time from zero to the surviving backward orbit must be
a multiple of a uniformly earlier period. All needed backward centers
then stay inside moving forward charts over a fixed larger disk.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

theorem grid_of_small {a m s : ℕ} {v : ℂ} (hs : s ≤ P.p m) (hv : v ∈ closedBall c (P.ρ m))
    (hl : ‖x v s‖ < 3/4 * P.δ * diam (P.X a 0)) : P.p a ∣ s := by
  by_contra hn
  have hh := P.sep a 0 s (fun h => hn (Nat.modEq_zero_iff_dvd.mp
    (show 0 ≡ s [MOD P.p a] from h).symm)) _ (P.mem a 0) _ (P.mem a s)
  rw [x_zero, zero_sub, norm_neg] at hh
  have h' := (mul_le_mul_of_nonneg_left (le_max_left _ _) P.pos.le).trans hh
  apply hl.not_ge
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 3/4)).trans
    ((P.ρ_scale m).point P.injective hs hv).1

namespace BackOrbit

variable {P} {R g : ℝ} {a m n : ℕ} {T : P.BackOrbit R}

structure Aligned (T : P.BackOrbit R) (H : T.Center (P.p m) n g) (a : ℕ) (t ε : ℝ) : Prop where
  fwd : t * H.r ≤ P.ρ m
  bwd : t * H.r < T.τ (H.k * P.p m)
  step : P.p a ∣ H.s
  last : ∀ u : ℂ, dist u c ≤ t * H.r →
    ‖T.y (H.k * P.p m) u‖ ≤ ε * diam (P.X a 0)
  charts : ∀ j, 0 < j → j ≤ H.k * P.p m → P.p a ∣ j →
    ∃ i, P.p a ∣ i ∧ i + P.p a ≤ P.p m ∧
      ∀ u : ℂ, dist u c ≤ t * H.r → ‖T.y j u - x u i‖ ≤ ε * diam (P.X a 0)

end BackOrbit

theorem align_center {g t ε : ℝ} (ht : 1 < t) (hg : t < g)
    (he : 0 < ε) (he' : ε < 3/4 * P.δ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ {R : ℝ} {T : P.BackOrbit R} {a m n : ℕ},
      a+e ≤ m → R ≤ P.ρ m → ∀ H : T.Center (P.p m) n g, T.Aligned H a t ε := by
  have ht' := zero_lt_one.trans ht
  have hg' := ht'.trans hg
  obtain ⟨e, he0, hf⟩ := P.backward_to_forward (div_nonneg ht'.le hg'.le)
    ((div_lt_one hg').mpr hg) he
  refine ⟨e, he0, ?_⟩
  intro R T a m n hm hr H
  let N := H.k * P.p m
  have hcap : T.τ N ≤ R := (T.decreasing (Nat.zero_le N)).trans_eq T.τ_zero
  have hD : g*H.r ≤ P.ρ m := H.margin.le.trans (hcap.trans hr)
  have hd := mul_pos hg' H.pos
  have h1 := mul_lt_mul_of_pos_right hg H.pos
  have h2 : H.r ≤ t * H.r := le_mul_of_one_le_left H.pos.le ht.le
  have htau := h1.trans H.margin
  have hρ := h1.le.trans hD
  have hq := P.inv_period_dvd (show a ≤ m by omega)
  have hb := hf T hm hd H.margin.le hD
  have heq : t/g * (g * H.r) = t * H.r := by rw [← mul_assoc, div_mul_cancel₀ _ hg'.ne']
  have hdvd : P.p m ∣ N := dvd_mul_left _ _
  obtain ⟨i, _, _, _, hi, hi'⟩ := hb N (Nat.mul_pos H.hk (P.positive_period m)) le_rfl
    (hq.trans hdvd)
  have hl (u : ℂ) (hu : dist u c ≤ t * H.r) :
      ‖T.y N u‖ ≤ ε * diam (P.X a 0) := by
    simpa only [hi hdvd, x_zero, sub_zero] using hi' u (by rwa [heq])
  refine ⟨hρ, htau, ?_, hl, ?_⟩
  · have hv := (mem_sphere.mp H.loc).trans_le h2
    apply P.grid_of_small H.hsp (mem_closedBall.mpr (hv.trans hρ))
    rw [H.join]
    exact (hl H.v hv).trans_lt (mul_lt_mul_of_pos_right he' (P.size a 0))
  · intro j hj hj' hjp
    obtain ⟨i, h, h', _, _, h''⟩ := hb j hj hj' hjp
    exact ⟨i, h, h', fun u hu => h'' u (by rwa [heq])⟩

end MandelbrotArea.Kurik.Rate.Phases
