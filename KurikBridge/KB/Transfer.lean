module

public import KB.TransferGerm
public import MLC.TnMD

public section

/-! # Pulling weak periodic multipliers back through a fixed straightening -/

open Set Metric Filter Topology MLC

namespace MandelbrotArea.Kurik

variable {c b β : ℂ} {q : ℕ} {U V N : Set ℂ} {h : ℂ → ℂ}

/-- The conjugacy on the filled set extends to a germ for each finite iterate.
The neighborhood can shrink as the iterate increases. -/
lemma hdat_iter_near (D : Tn.HDat c q b U V N h β)
    {x : ℂ} (hx : x ∈ HC.Kf (f c)^[q] U) (j : ℕ) :
    ∀ᶠ u in 𝓝 x, h ((f c)^[q * j] u) = (f b)^[j] (h u) := by
  have stay (i : ℕ) : ∀ᶠ u in 𝓝 x, (f c)^[q * i] u ∈ N :=
    (Pseudo.f_iter_diff c (q * i)).continuous.continuousAt.eventually
      (D.dat.opN.mem_nhds (D.dat.sub (Tn.dat_iter D.dat hx i).1))
  induction j with
  | zero =>
    rw [Nat.mul_zero]
    exact Eventually.of_forall fun u => rfl
  | succ j ih =>
    filter_upwards [stay j, stay (j+1), ih] with u hu hu' he
    have e : (f c)^[q * (j+1)] u = (f c)^[q] ((f c)^[q * j] u) := by
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply]
    rw [e] at hu' ⊢
    rw [D.dat.conj _ hu hu', he, Function.iterate_succ_apply']

/-- The full forward orbit of a periodic point lies in a finite set. -/
lemma periodic_mem_fill {n : ℕ} {z : ℂ} (hn : 0 < n) (hz : (f b)^[n] z = z) :
    z ∈ Prim.fill b := by
  have hp : Function.IsPeriodicPt (f b) n z := hz
  refine ((finite_Iio n).image (fun j => (f b)^[j] z)).isBounded.subset ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨j % n, Nat.mod_lt j hn, hp.iterate_mod_apply j⟩

/-- One constant works simultaneously for all cycles being lifted and all
powers at each cycle. No least-period assumption is needed. -/
theorem transfer_periodic_powers (D : Tn.HDat c q b U V N h β) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ (n : ℕ) (z : ℂ), 0 < n → (f b)^[n] z = z →
      ∃ x : ℂ, h x = z ∧ (f c)^[q * n] x = x ∧
        ∀ k : ℕ, ‖deriv (f b)^[n] z‖ ^ k < 2 → ‖deriv (f c)^[q * n] x‖ ^ k ≤ S := by
  obtain ⟨H, hH⟩ := D.mqc
  obtain ⟨S, hS, bound⟩ := inverse_ratio_for_germs hH D.pos
  refine ⟨S, hS, ?_⟩
  intro n z hn hz
  obtain ⟨x, hx, rfl⟩ : z ∈ h '' HC.Kf (f c)^[q] U := by
    rw [D.dat.img]
    exact periodic_mem_fill hn hz
  obtain ⟨hx', hconj⟩ := Tn.dat_iter D.dat hx n
  have fx : (f c)^[q * n] x = x :=
    D.dat.inj (D.dat.sub hx') (D.dat.sub hx) (hconj.trans hz)
  refine ⟨x, rfl, fx, ?_⟩
  intro k hk
  have near := hdat_iter_near D hx (n * k)
  rw [← Nat.mul_assoc, Function.iterate_mul _ (q * n) k, Function.iterate_mul _ n k] at near
  have hF := HasDerivAt.iterate _ (Pseudo.f_iter_diff c (q * n) x).hasDerivAt fx k
  have hG := HasDerivAt.iterate _ (Pseudo.f_iter_diff b n (h x)).hasDerivAt hz k
  rw [← norm_pow] at hk ⊢
  exact bound _ _ _ _ _ (D.dat.sub hx) hF hG
    (Function.iterate_fixed fx k) (Function.iterate_fixed hz k) near hk

/-- Arbitrarily small excess over unit multiplier norm transfers through a
fixed renormalization. The original iterate is the period times the return time. -/
theorem transfer_weak (hq : 0 < q) (D : Tn.HDat c q b U V N h β)
    (weak : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℂ),
      0 < n ∧ (f b)^[n] z = z ∧ ‖deriv (f b)^[n] z‖ < 1 + ε) :
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℂ),
      0 < n ∧ (f c)^[n] z = z ∧ ‖deriv (f c)^[n] z‖ < 1 + ε := by
  obtain ⟨S, _, lift⟩ := transfer_periodic_powers D
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt S (lt_add_of_pos_right 1 hε)
  have lim : Tendsto (fun δ : ℝ => (1 + δ) ^ k) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun δ : ℝ => (1 + δ) ^ k) := by fun_prop
    simpa only [add_zero, one_pow] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδk⟩ := (pos.and (lim.eventually_lt_const one_lt_two)).exists
  obtain ⟨n, z, hn, hz, hμ⟩ := weak δ hδ
  obtain ⟨x, _, fx, hx⟩ := lift n z hn hz
  refine ⟨q * n, x, Nat.mul_pos hq hn, fx, lt_of_pow_lt_pow_left₀ k (by positivity) ?_⟩
  exact (hx k ((pow_le_pow_left₀ (norm_nonneg _) hμ.le k).trans_lt hδk)).trans_lt hk

end MandelbrotArea.Kurik
