module

public import MandelbrotArea.QuadTransferHiddenBoundarySplitBridge

/-!
# Pass 61: Pointwise `Controlled`/`SlowRate` on `interior M`/`hidden`, `exp(ε · n^(2/3))` Derivative & Partial-Sum Bounds, and Unified A.E. Profile on `InfiniteReturns`

This module combines Pass 60 (`QuadTransferHiddenBoundarySplitBridge`) with prebuilt
`Continuation`, `Residual`, `Rate`, and `Shells` (prebuilt `.olean` imports only):

1. **Pointwise `Controlled` and `SlowRate` on `interior M` and `hidden` (no a.e. exception):**
   - `controlled_of_mem_interior_M`: every `c ∈ interior M` satisfies `Controlled c` (taking
     `d := fun _ ↦ 0` on a closed ball inside `M` via `critical_bound`).
   - `slowRate_of_mem_hidden`: every `c ∈ hidden` satisfies `SlowRate c`.
2. **Explicit `exp(ε · n^(2/3))` bounds from `SlowRate c`:**
   - `deriv_critical_le_exp_rpow_of_slowRate`: for every `c` with `SlowRate c` and every
     `ε > 0`, `∀ᶠ n in atTop, ‖deriv (critical n) c‖ ≤ Real.exp (ε * (n : ℝ) ^ ((2 : ℝ) / 3))`.
   - `sum_inv_dyn_le_poly_exp_of_slowRate`: for every `InfiniteReturns c` with `SlowRate c`
     and every `ε > 0`, `∀ᶠ n in atTop, ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ≤ ((n : ℝ) + 1) ^ 3 * Real.exp (ε * (n : ℝ) ^ ((2 : ℝ) / 3))`.
3. **Non-asymptotic-periodicity & unified a.e. profile on `InfiniteReturns`:**
   - `infiniteReturns_jump_not_tendsto_zero`: for every `c ∈ residual`, `q > 0`, and `m : ℕ`,
     `¬Tendsto (fun n ↦ ‖jump m q n c‖) atTop (𝓝 0)`.
   - `infiniteReturns_ae_full_profile`: for almost every `c` with `InfiniteReturns c`,
     simultaneously: `c ∈ residual`, `Controlled c`, `SlowRate c`, `¬Expanding c`,
     `¬SummableOrbit.Regular c`, `∀ q > 0, ∀ m, ¬Tendsto (fun n ↦ ‖jump m q n c‖) atTop (𝓝 0)`,
     and `c ∈ remainingBoundary ∨ c ∈ hidden`.
   - `infiniteReturns_ae_deriv_and_sum_inv_dyn_subexp_two_thirds`: for almost every `c` with
     `InfiniteReturns c` and every `ε > 0`, both `‖deriv (critical n) c‖` and
     `‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ / ((n : ℝ) + 1) ^ 3` are eventually bounded by
     `Real.exp (ε * (n : ℝ) ^ ((2 : ℝ) / 3))`.

All 7 theorems are strictly unconditional structural results. Unconditional
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction

/-- **Every `c ∈ interior M` is pointwise `Controlled c` (with zero shrinkage `d ≡ 0`):** -/
public theorem controlled_of_mem_interior_M {c : ℂ} (hint : c ∈ interior M) :
    Controlled c := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hint
  refine ⟨R / 2, fun _ ↦ 0, half_pos hR, fun _ ↦ ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
  · simp
  · intro n w hw
    have hrad : radius (R / 2) (fun _ ↦ 0) n = R / 2 := by
      simp [radius]
    rw [hrad] at hw
    have hw_ball : w ∈ ball c R := by
      rw [mem_ball]
      rw [mem_closedBall] at hw
      linarith
    have hwM : w ∈ M := interior_subset (hball hw_ball)
    exact (critical_bound hwM n).trans (by norm_num)

/-- **Every `c ∈ hidden` is pointwise `SlowRate c`:** -/
public theorem slowRate_of_mem_hidden {c : ℂ} (hh : c ∈ hidden) :
    SlowRate c :=
  slowRate_of_controlled (controlled_of_mem_interior_M hh.1)

/-- **Explicit `exp(ε · n^(2/3))` parameter-derivative upper bound from `SlowRate c`:** -/
public theorem deriv_critical_le_exp_rpow_of_slowRate {c : ℂ} (hsr : SlowRate c)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖deriv (critical n) c‖ ≤ Real.exp (ε * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  have ht := (hsr 1).eventually (gt_mem_nhds (pow_pos hε 3))
  filter_upwards [ht, eventually_ge_atTop 1] with n hlt hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hiter : iteratedDeriv 1 (critical n) c = deriv (critical n) c := congrFun iteratedDeriv_one c
  rw [hiter] at hlt
  have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hcube : (Real.log (max 1 ‖deriv (critical n) c‖)) ^ 3 < ε ^ 3 * (n : ℝ) ^ 2 := by
    rwa [div_lt_iff₀ hsq_pos] at hlt
  have hrhs : ε ^ 3 * (n : ℝ) ^ 2 = (ε * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [hrhs] at hcube
  have hlog_le : Real.log (max 1 ‖deriv (critical n) c‖) ≤ ε * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    by_contra hgt
    push Not at hgt
    have hpow := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
    linarith
  have hmax_pos : (0 : ℝ) < max 1 ‖deriv (critical n) c‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hmax_pos] at hexp
  exact (le_max_right 1 _).trans hexp

/-- **Explicit `(n+1)^3 · exp(ε · n^(2/3))` upper bound on `‖∑_{i≤n} (dyn c i)⁻¹‖`:** -/
public theorem sum_inv_dyn_le_poly_exp_of_slowRate {c : ℂ} (s : InfiniteReturns c)
    (hsr : SlowRate c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ≤
        ((n : ℝ) + 1) ^ (3 : ℕ) * Real.exp (ε * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  filter_upwards [deriv_critical_le_exp_rpow_of_slowRate hsr hε] with n hderiv
  have hd_ne : dyn c n ≠ 0 := s.nonzero n
  have hratio : ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ =
      ‖(dyn c n)⁻¹‖ * ‖deriv (critical n) c‖ := by
    rw [← norm_mul, mul_comm, ← div_eq_mul_inv, ratio_up_to hd_ne]
  have hopt : ‖(dyn c n)⁻¹‖ ≤ ((n : ℝ) + 1) ^ Optimal.exponent := Optimal.returns s n
  have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow : ((n : ℝ) + 1) ^ Optimal.exponent ≤ ((n : ℝ) + 1) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase Optimal.exponent_lt.le
  have h3 : ((n : ℝ) + 1) ^ (3 : ℝ) = ((n : ℝ) + 1) ^ (3 : ℕ) := Real.rpow_natCast _ 3
  have hinv_le : ‖(dyn c n)⁻¹‖ ≤ ((n : ℝ) + 1) ^ (3 : ℕ) := hopt.trans (hrpow.trans_eq h3)
  rw [hratio]
  exact mul_le_mul hinv_le hderiv (norm_nonneg _) (by positivity)

/-- **Every `c ∈ residual` never asymptotically approaches any periodic cycle (`jump_impossible`):** -/
public theorem infiniteReturns_jump_not_tendsto_zero {c : ℂ} (hres : c ∈ residual)
    {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ¬Tendsto (fun n ↦ ‖jump m q n c‖) atTop (𝓝 0) :=
  jump_impossible hres.1 hres.2.1 hres.2.2.1 hq m

/-- **Unified a.e. profile of `InfiniteReturns`:**
Almost every `InfiniteReturns` parameter simultaneously lies in `residual`, is `Controlled` and
`SlowRate`, is `¬Expanding` and `¬SummableOrbit.Regular`, never approaches any periodic cycle,
and lies in `remainingBoundary ∨ hidden`. -/
public theorem infiniteReturns_ae_full_profile :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c →
      c ∈ residual ∧ Controlled c ∧ SlowRate c ∧ ¬Expanding c ∧ ¬SummableOrbit.Regular c ∧
      (∀ q : ℕ, 0 < q → ∀ m : ℕ, ¬Tendsto (fun n ↦ ‖jump m q n c‖) atTop (𝓝 0)) ∧
      (c ∈ remainingBoundary ∨ c ∈ hidden) := by
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_residual, controlled_ae,
    eventuallyEqSet_iff.mp split_ae] with c hres hctrl hsplit s
  have he := s.exceptional_mem
  have hr : c ∈ residual := hres.mp he
  have hc : Controlled c := hctrl he.1
  have hsr : SlowRate c := slowRate_of_controlled hc
  refine ⟨hr, hc, hsr, infiniteReturns_not_expanding s, infiniteReturns_not_regular s,
    fun _ hq m ↦ infiniteReturns_jump_not_tendsto_zero hr hq m, ?_⟩
  rcases hsplit.mp he with hfr | hi
  · exact Or.inl ⟨hfr, hr, hc, hsr⟩
  · exact Or.inr (hidden_eq.symm ▸ hi)

/-- **A.e. `exp(ε · n^(2/3))` derivative & partial-sum envelope on `InfiniteReturns`:** -/
public theorem infiniteReturns_ae_deriv_and_sum_inv_dyn_subexp_two_thirds :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c →
      ∀ ε : ℝ, 0 < ε →
        (∀ᶠ n : ℕ in atTop, ‖deriv (critical n) c‖ ≤ Real.exp (ε * (n : ℝ) ^ ((2 : ℝ) / 3))) ∧
        (∀ᶠ n : ℕ in atTop, ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ≤
          ((n : ℝ) + 1) ^ (3 : ℕ) * Real.exp (ε * (n : ℝ) ^ ((2 : ℝ) / 3))) := by
  filter_upwards [infiniteReturns_ae_full_profile] with c hc s ε hε
  have hsr := (hc s).2.2.1
  exact ⟨deriv_critical_le_exp_rpow_of_slowRate hsr hε,
    sum_inv_dyn_le_poly_exp_of_slowRate s hsr hε⟩

end
end MandelbrotArea.Periods
