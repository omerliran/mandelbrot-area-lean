module

public import KB.BackChain

/-!
# The first drop in a block and its surviving backward branches

The terminal point is chosen at the start of the last plateau. Its
distance is the terminal radius. All earlier branches on the plateau's
left survive there. In particular, a forward disk forces survival of
the backward orbit to the same time.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

variable {c u : ℂ} {N i j : ℕ} {r : ℝ}

theorem pairScale.sep (h : pairScale c N r) (hij : i < j) (hj : j ≤ N)
    (hu : u ∈ closedBall c r) : x u i ≠ x u j := by
  intro he
  have hh := h i j hij hj u hu
  rw [he, sub_self, zero_div, zero_sub, norm_neg, norm_one] at hh
  norm_num at hh

theorem pairScale.nonreturn (h : pairScale c N r) (hp : 0 < i) (hi : i ≤ N)
    (hu : u ∈ closedBall c r) : x u i ≠ 0 :=
  (h.sep hp hi hu).symm

namespace Phases.BackOrbit

variable {P : Phases c} {R : ℝ} (T : P.BackOrbit R)

theorem first_plateau (hij : i ≤ j) (h : T.τ j < T.τ i) :
    ∃ k, i ≤ k ∧ k < j ∧ T.τ (k+1) = T.τ j ∧ T.τ j < T.τ k := by
  induction j with
  | zero => simp only [Nat.le_zero.mp hij, lt_self_iff_false] at h
  | succ j ih =>
    rcases (T.decreasing (Nat.le_succ j)).eq_or_lt with he | hs
    · have hi : i ≤ j := by
        by_contra! hn
        exact h.not_ge (T.decreasing hn)
      obtain ⟨k, hk, hk', he', hl⟩ := ih hi (he ▸ h)
      exact ⟨k, hk, by omega, he'.trans he.symm, he.trans_lt hl⟩
    · have hi : i ≤ j := by
        by_contra! hn
        exact h.not_ge (T.decreasing hn)
      exact ⟨j, hi, Nat.lt_succ_self _, rfl, hs⟩

theorem collision (hij : i ≤ j) (h : T.τ j < T.τ i) :
    ∃ (ν : ℕ) (v : ℂ), i < ν ∧ ν ≤ j ∧ v ∈ sphere c (T.τ j) ∧
      x v (ν-i) = T.y i v ∧ x v ν = 0 ∧ ∀ s, 1 ≤ s → s < ν → x v s ≠ 0 := by
  obtain ⟨k, hi, hj, he, hl⟩ := T.first_plateau hij h
  obtain ⟨v, hv, _, hf, hp, hn⟩ := T.orbit_at_drop (he.trans_lt hl)
  rw [he] at hv
  refine ⟨k+1, v, by omega, hj, hv, ?_, hp, hn⟩
  simpa only [Nat.sub_sub_self (show i ≤ k+1 by omega)] using
    hf (k+1-i) (by omega) (by omega)

theorem survives (hs : pairScale c N r) (hr : r ≤ R) : r ≤ T.τ N := by
  by_contra! h
  obtain ⟨ν, v, hp, hn, hv, _, he, _⟩ := T.collision (Nat.zero_le N)
    (by rw [T.τ_zero]; exact h.trans_le hr)
  exact hs.nonreturn hp hn (mem_closedBall.mpr ((mem_sphere.mp hv).trans_le h.le)) he

theorem survives_level {n : ℕ} (hr : P.ρ n ≤ R) : P.ρ n ≤ T.τ (P.p n) :=
  T.survives (P.ρ_scale n) hr

end Phases.BackOrbit
end MandelbrotArea.Kurik.Rate
