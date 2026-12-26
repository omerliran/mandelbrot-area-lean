module

public import KB.SecantComparison

/-!
# Shadowing contradicts an active secant on a sufficiently small disk

No direction is chosen for the active pair. The reference points lie
in the shorter forward horizon, where Schwarz already gives a strong
bound on the complex ratio.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

theorem no_shadow {R : ℝ} (T : P.BackOrbit R) {m n t N : ℕ} {S H D : ℝ}
    (hn : m+1+t = n) (hN : P.p n ≤ N) (hdvd : P.p (n+1) ∣ N)
    (hb : PointBound (P.A/P.δ) S)
    (ht : H ≤ 1/2) (hs : 4*H*Real.log ((2*S+1)/P.separation t) ≤ 1/32)
    (hd : 0 < D) (hρ : P.ρ n ≤ H * (D/2)) (hr : P.ρ n / P.ρ (m+1) ≤ 1/16)
    (hτ : D ≤ T.τ N) (h : P.Shadows T m n N (P.separation t/128)) : False := by
  obtain ⟨u, hu, j, hj, i, hi, ha⟩ := P.ρ_active n
  have hu' := sphere_subset_closedBall hu
  have hc := mem_closedBall_self (x := c) (P.ρ_pos n).le
  have hmu := (mem_sphere.mp hu).trans_le hρ
  have ha' : u ∈ ball c D := mem_ball.mpr (by
    linarith only [hmu, hd, mul_le_mul_of_nonneg_right ht hd.le])
  obtain ⟨k, l, E, hk, hl, he, di, dj, dk, dl, hall⟩ := P.reference hn hi hj
  have hln := hl.trans ((strictMono_nat_of_lt_succ P.lt).monotone (by omega : m+1 ≤ n))
  obtain ⟨hx, hp, _, _, _⟩ := hall _ (P.forward_in_phase n)
  obtain ⟨hy, hq, hq', h₁, h₂⟩ := hall _ (T.base_phase hN hdvd)
  have M := T.motion hN hd hτ
  have hvar := M.variation hb hi hj hk hln (P.ref_distance h₁ hq) (P.ref_distance h₂ hq)
    (P.separation_pos t) ((mul_le_mul_of_nonneg_left hq' (P.separation_pos t).le).trans hy)
    ht hmu hs
  have hα := P.separation_pos t
  have hpe := (mul_le_mul_of_nonneg_right (P.separation_le t) he.le).trans hp
  have hra {z : ℂ} (hz : z ∈ closedBall c (P.ρ n)) := h.pair hα (hi.le.trans hj) hj di dj hx hz
  have hrb {z : ℂ} (hz : z ∈ closedBall c (P.ρ n)) := h.pair hα (hk.le.trans hln) hln dk dl hpe hz
  have hsep := M.sep i (hi.le.trans hj) j hj hi.ne c (mem_ball_self hd)
  have hsep' := M.sep k (hk.le.trans hln) l hln hk.ne
  exact ha.not_lt (secant_transfer (sub_ne_zero.mpr (P.injective.ne hi.ne))
    (sub_ne_zero.mpr hsep) (sub_ne_zero.mpr (hsep' c (mem_ball_self hd)))
    (sub_ne_zero.mpr (hsep' u ha')) (hra hc) (hra hu') (hrb hc) (hrb hu')
    (P.short_change hk hl hu' hr) hvar)

end MandelbrotArea.Kurik.Rate.Phases
