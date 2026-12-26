module

public import KB.BackCollision

/-!
# A center with a fixed margin of analytic continuation

Losing half a radius in at most Q blocks forces a single loss by a
factor depending only on Q. At the first index on the last plateau
of that block we have a center and the earlier branches continue
on the larger disk.
-/

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem small_factor (Q : ℕ) : ∃ g : ℝ, 1 < g ∧ g^Q < 2 := by
  have h : ∀ᶠ g : ℝ in 𝓝[>] (1:ℝ), g^Q < 2 :=
    ((continuous_id.pow Q).continuousWithinAt (x := (1:ℝ)) (s := Ioi 1)).eventually
      (gt_mem_nhds (by simp : (1:ℝ)^Q < 2))
  exact ((show ∀ᶠ g : ℝ in 𝓝[>] (1:ℝ), 1 < g from self_mem_nhdsWithin).and h).exists

theorem block_drop {n Q : ℕ} {g : ℝ} (hg : 1 < g) (hq : g^Q < 2)
    (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hn : 1 ≤ n) (hnq : n ≤ Q)
    (hl : a n < a 1 / 2) : ∃ i, 1 ≤ i ∧ i < n ∧ g * a (i+1) < a i := by
  by_contra! h
  have hp := zero_lt_one.trans hg
  have hh (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) : a 1 ≤ g^j * a j := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [pow_one]
      exact le_mul_of_one_le_left (ha 1).le hg.le
    | succ j hj ih =>
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h j hj hj') (pow_nonneg hp.le j)
  have hm := (pow_le_pow_right₀ hg.le hnq).trans_lt hq
  exact hl.not_ge (div_le_iff₀' (by norm_num : (0:ℝ) < 2) |>.mpr
    ((hh n hn le_rfl).trans (mul_le_mul_of_nonneg_right hm.le (ha n).le)))

namespace Phases.BackOrbit

variable {c : ℂ} {P : Phases c} {R : ℝ} (T : P.BackOrbit R)

structure Center (p n : ℕ) (g : ℝ) where
  k : ℕ
  s : ℕ
  v : ℂ
  r : ℝ
  hk : 1 ≤ k
  hn : k < n
  hs : 1 ≤ s
  hsp : s ≤ p
  pos : 0 < r
  margin : g*r < T.τ (k*p)
  loc : v ∈ sphere c r
  join : x v s = T.y (k*p) v
  period : x v (k*p+s) = 0
  exact_period : ∀ t, 1 ≤ t → t < k*p+s → x v t ≠ 0

theorem center_of_drop {p n Q : ℕ} {g : ℝ} (hg : 1 < g) (hq : g^Q < 2)
    (hn : 1 ≤ n) (hnq : n ≤ Q) (ht : T.τ p = R) (hl : T.τ (n*p) < R/2) :
    Nonempty (T.Center p n g) := by
  obtain ⟨k, hk, hkn, hd⟩ := block_drop hg hq (fun j => T.τ (j*p))
    (fun _ => T.positive _) hn hnq (by simpa only [one_mul, ht] using hl)
  have hle : k*p ≤ (k+1)*p := Nat.mul_le_mul_right p (Nat.le_succ k)
  have hl' := (le_mul_of_one_le_left (T.positive ((k+1)*p)).le hg.le).trans_lt hd
  obtain ⟨ν, v, hν, hν', hv, hj, he, hx⟩ := T.collision hle hl'
  rw [Nat.succ_mul] at hν'
  refine ⟨⟨k, ν-k*p, v, _, hk, hkn, by omega, by omega, T.positive _, hd, hv, hj, ?_, ?_⟩⟩
  · rwa [Nat.add_sub_of_le hν.le]
  · rwa [Nat.add_sub_of_le hν.le]

end Phases.BackOrbit
end MandelbrotArea.Kurik.Rate
