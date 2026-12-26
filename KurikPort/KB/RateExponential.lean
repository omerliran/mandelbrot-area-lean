module

public import KB.RateContraction

/-!
# Exponential decay of the actual secant radii

Monotonicity fills the intermediate levels between consecutive blocks.
The record subsequence retains its separate comparison with earlier levels.
-/

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

theorem ρ_antitone : Antitone P.ρ := by
  intro n m h
  obtain ⟨u, hu, j, hj, i, hij, he⟩ := P.ρ_active n
  by_contra! hlt
  have hb : u ∈ ball c (P.ρ m) := mem_ball.mpr ((mem_sphere.mp hu).trans_lt hlt)
  exact (within_radius hij (hj.trans ((strictMono_nat_of_lt_succ P.lt).monotone h)) hb).ne he

theorem exponential_radii :
    ∃ γ : ℝ, 1 < γ ∧ Tendsto (fun n : ℕ => γ ^ n * P.ρ n) atTop (𝓝 0) := by
  obtain ⟨d, hd, κ, hk, hk', h⟩ := P.block_contraction
  obtain ⟨γ, hγ, ht⟩ := P.weighted_decay h hk hk' P.ρ P.ρ_scale P.ρ_pos
  have hp := zero_lt_one.trans hγ
  refine ⟨γ, hγ, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨J, hj⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (div_pos he (pow_pos hp d))))
  refine eventually_atTop.2 ⟨3 + J*d, fun n hn => ?_⟩
  let j := (n - 3) / d
  have hj' : J ≤ j := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have h1 : 3 + j*d ≤ n := by have : j*d ≤ n-3 := Nat.div_mul_le_self _ _; omega
  have h2 : n ≤ 3 + j*d + d := by
    have : n-3 < (j+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self j)
    rw [Nat.succ_mul] at this
    omega
  have he' := (lt_div_iff₀ (pow_pos hp d)).mp (hj j hj')
  rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (pow_pos hp _) (P.ρ_pos n))]
  refine lt_of_le_of_lt (mul_le_mul (pow_le_pow_right₀ hγ.le h2)
    (P.ρ_antitone h1) (P.ρ_pos _).le (pow_nonneg hp.le _)) ?_
  rwa [pow_add, mul_right_comm]

end MandelbrotArea.Kurik.Rate.Phases
