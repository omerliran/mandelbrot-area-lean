module

public import MandelbrotArea.QuadTransferPersistentPairsFirstJumpLimitBridge
public import MandelbrotArea.QuadTransferHiddenBoundarySplitBridge

/-!
# Pass 117: Strong-Induction First-Jump Cascade, Period-Doubling Exact Plateau, and Hidden/RemainingBoundary PersistentPairs Split

This module advances our original mathematical proof attack on the exact remaining bottleneck
Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c from Pass 116:

1. Exact [0, N] plateau vs strict annular drop cascade (persistentPairs_exact_plateau_or_annular_step_at_N):
   By strong induction on period H, for any InfiniteReturns c, Slow c z n A B, Both c z n N ε,
   and Stops c z n H₀, EITHER:
   - (Exact plateau) period H₀ ≤ n - N and radius c z n j = reach c z n with exact equality for all j ≤ N, OR
   - (Strict annular drop) n - N < period H₀ and there exist s ≤ N and a terminal component H* with
     Stops c ((quad c)^[s] z) (n - s) H*, Stops c ((quad c)^[N] z) (n - N) H*,
     period H* < period H₀, period H* ≤ n - N,
     dist c (central H₀).val < dist c (central H*).val ≤ (1 + ε) * dist c (central H₀).val,
     and radius c z n j = dist c (central H*).val identically on [s, n - period H*].
2. Period-doubling exact-plateau lock (persistentPairs_period_doubling_forces_exact_plateau):
   In the period-doubling branch of Pair (period G = 2 * period H ∧ 2 * period H + N < n),
   the strict annular drop is impossible: radius c z n j = reach c z n holds with exact equality
   for all j ≤ period H + N (and in particular for all j ≤ 2 * N).
3. Terminal stopping-component asymptotics (persistentPairs_terminal_component_asymptotics):
   Along the Pass 116 canonical witness sequence (n_k, z_k, H_k, G_k) on coreExceptional ∩ InfiniteReturns,
   the terminal components H*_k stopping ((quad c)^[k] (z_k), n_k - k) satisfy period (H*_k) ≤ n_k - k,
   period (H*_k) ≤ period (H_k), dist c (central H*_k) → infDist c Mᶜ, and
   dist c (central H*_k) / dist c (central H_k) → 1.
4. Combined hidden queer-component obstruction (persistentPairs_hidden_sphere_twin_and_deriv_cap):
   For every c ∈ Periods.hidden ∩ coreExceptional ∩ InfiniteReturns, combines 0 < infDist c Mᶜ,
   uniform Cauchy derivative cap ‖deriv (critical j) c‖ ≤ 4 / R, linear response lower bound,
   and simultaneous twin diverging-period/score accumulation at w ∈ sphere c (infDist c Mᶜ).
5. Upgraded remainingBoundary + hidden PersistentPairs measure split
   (infiniteReturns_null_iff_remainingBoundary_and_hidden_persistentPairs_null):
   Eliminates interior M \ hidden unconditionally and reduces volume {c | InfiniteReturns c} = 0
   to the remainingBoundary and hidden halves of InfiniteReturns ∩ PersistentPairs.
-/

namespace MandelbrotArea.QuadTransferPersistentPairsCascadeHiddenBridge

noncomputable section

open scoped Topology
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Susceptibility
open MandelbrotArea.Periods.QuadTransferPersistentPairsSurgeryEightfoldBridge
open MandelbrotArea.QuadTransferPersistentPairsFirstJumpLimitBridge

private lemma cascade_step_ind {c z : ℂ} {n N : ℕ} {ε : ℝ}
    (hinf : InfiniteReturns c) (hzero : (quad c)^[n] z = 0)
    (hNn : N < n)
    (hboth_rad : ∀ j ≤ N, reach c z n ≤ radius c z n j ∧ radius c z n j ≤ (1 + ε) * reach c z n) :
    ∀ p : ℕ, ∀ (s : ℕ) (H : ↑components),
      s ≤ N →
      Stops c ((quad c)^[s] z) (n - s) H →
      period H = p →
      ∃ s' : ℕ, ∃ H' : ↑components,
        s ≤ s' ∧ s' ≤ N ∧
        Stops c ((quad c)^[s'] z) (n - s') H' ∧
        period H' ≤ period H ∧
        period H' ≤ n - N ∧
        dist c (central H).val ≤ dist c (central H').val ∧
        dist c (central H').val ≤ (1 + ε) * reach c z n ∧
        (n - N < period H → period H' < period H ∧ dist c (central H).val < dist c (central H').val) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro s H hs hstop hp
    have hper_le : period H ≤ n - s := hstop.le
    by_cases hcase : period H ≤ n - N
    · refine ⟨s, H, le_rfl, hs, hstop, le_rfl, hcase, le_rfl, ?_, fun hlt => (hlt.not_ge hcase).elim⟩
      rw [hstop.dist_eq]
      exact (hboth_rad s hs).2
    · push Not at hcase
      have hper_gt1 : 1 < period H := by omega
      have hs1_le : n - period H + 1 ≤ N := by omega
      have hs_lt_s1 : s < n - period H + 1 := by omega
      set s₁ : ℕ := n - period H + 1
      have hsub : n - s₁ = period H - 1 := by omega
      have hrem : (quad c)^[n - s₁] ((quad c)^[s₁] z) = 0 := remains hzero (by omega)
      obtain ⟨H₁, hstop₁⟩ := Ramified.stops hinf (by omega : 0 < n - s₁) hrem
      have hper₁_lt : period H₁ < period H := by
        have := hstop₁.le
        omega
      have hdist_lt : dist c (central H).val < dist c (central H₁).val := by
        have hjump := hstop.jump hper_gt1
        have hidx : (n - s) - period H + 1 + s = s₁ := by omega
        have hsub2 : (n - s) - ((n - s) - period H + 1) = n - s₁ := by omega
        have hrad_eq : radius c ((quad c)^[s] z) (n - s) ((n - s) - period H + 1) =
            reach c ((quad c)^[s₁] z) (n - s₁) := by
          unfold Ramified.radius
          rw [← Function.iterate_add_apply, hidx, hsub2]
        rw [hstop.dist_eq, hstop₁.dist_eq, ← hrad_eq]
        exact hjump
      obtain ⟨s', H', hs₁_le', hs'_le, hstop', hper'_le, hper'_nN, hdist'_ge, hdist'_ub, _⟩ :=
        ih (period H₁) (hp ▸ hper₁_lt) s₁ H₁ hs1_le hstop₁ rfl
      refine ⟨s', H', le_trans hs_lt_s1.le hs₁_le', hs'_le, hstop',
        le_trans hper'_le hper₁_lt.le, hper'_nN,
        le_trans hdist_lt.le hdist'_ge, hdist'_ub, ?_⟩
      intro _
      exact ⟨lt_of_le_of_lt hper'_le hper₁_lt, lt_of_lt_of_le hdist_lt hdist'_ge⟩

/-- Original Theorem 1 (Exact [0, N] plateau vs strict annular drop cascade):
For any InfiniteReturns c, Slow c z n A B, Both c z n N ε, and Stops c z n H₀, EITHER:
- (Exact plateau) period H₀ ≤ n - N and radius c z n j = reach c z n for all j ≤ N, OR
- (Strict annular drop) n - N < period H₀ and there exist s ≤ N and a terminal component H*
  stopping both ((quad c)^[s] z, n - s) and ((quad c)^[N] z, n - N), with
  period H* < period H₀, period H* ≤ n - N,
  dist c (central H₀).val < dist c (central H*).val ≤ (1 + ε) * dist c (central H₀).val,
  and radius c z n j = dist c (central H*).val identically on [s, n - period H*]. -/
public theorem persistentPairs_exact_plateau_or_annular_step_at_N
    {c z : ℂ} {n N : ℕ} {A B ε : ℝ} {H₀ : ↑components}
    (hinf : InfiniteReturns c) (hslow : Slow c z n A B)
    (hboth : Both c z n N ε) (hstop : Stops c z n H₀) :
    (period H₀ ≤ n - N ∧ ∀ j ≤ N, radius c z n j = reach c z n) ∨
    (n - N < period H₀ ∧ ∃ s ≤ N, ∃ Hstar : ↑components,
      Stops c ((quad c)^[s] z) (n - s) Hstar ∧
      Stops c ((quad c)^[N] z) (n - N) Hstar ∧
      period Hstar < period H₀ ∧
      period Hstar ≤ n - N ∧
      dist c (central H₀).val < dist c (central Hstar).val ∧
      dist c (central Hstar).val ≤ (1 + ε) * dist c (central H₀).val ∧
      ∀ j, s ≤ j → j ≤ n - period Hstar → radius c z n j = dist c (central Hstar).val) := by
  obtain ⟨hNn, _, hboth_rad⟩ := hboth
  by_cases hcase : period H₀ ≤ n - N
  · left
    refine ⟨hcase, fun j hj => ?_⟩
    have hsumj : j + period H₀ ≤ n := by omega
    have hinh : Stops c ((quad c)^[j] z) (n - j) H₀ := hstop.inherit hinf hslow.1 hsumj
    calc
      radius c z n j = reach c ((quad c)^[j] z) (n - j) := rfl
      _ = dist c (central H₀).val := hinh.dist_eq.symm
      _ = reach c z n := hstop.dist_eq
  · right
    push Not at hcase
    have hstop0 : Stops c ((quad c)^[0] z) (n - 0) H₀ := by simpa using hstop
    obtain ⟨s, Hstar, _, hs_le, hstop_s, _, hper_nN, _, hdist_ub, hstrict⟩ :=
      cascade_step_ind hinf hslow.1 hNn hboth_rad (period H₀) 0 H₀ (Nat.zero_le N) hstop0 rfl
    obtain ⟨hper_lt, hdist_lt⟩ := hstrict hcase
    have hplat : ∀ j, s ≤ j → j ≤ n - period Hstar →
        Stops c ((quad c)^[j] z) (n - j) Hstar := by
      intro j hjs hj_le
      have hrem_s : (quad c)^[n - s] ((quad c)^[s] z) = 0 := remains hslow.1 (by omega)
      have hinh := hstop_s.inherit hinf hrem_s (j := j - s) (by omega)
      have hadd : (j - s) + s = j := Nat.sub_add_cancel hjs
      have hsub : (n - s) - (j - s) = n - j := by omega
      rw [← Function.iterate_add_apply, hadd, hsub] at hinh
      exact hinh
    have hstop_N : Stops c ((quad c)^[N] z) (n - N) Hstar :=
      hplat N hs_le (by omega)
    refine ⟨hcase, s, hs_le, Hstar, hstop_s, hstop_N, hper_lt, hper_nN, hdist_lt, ?_, ?_⟩
    · rwa [hstop.dist_eq]
    · intro j hjs hj_le
      exact (hplat j hjs hj_le).dist_eq.symm

/-- Original Theorem 2 (Period-doubling branch forces exact plateau):
In the period-doubling branch of Pair (period G = 2 * period H ∧ 2 * period H + N < n),
radius c z n j = reach c z n holds with exact equality for every j ≤ period H + N
(and in particular for every j ≤ 2 * N when N < period H). -/
public theorem persistentPairs_period_doubling_forces_exact_plateau
    {c z : ℂ} {n N : ℕ} {A B : ℝ} {H G : ↑components}
    (hinf : InfiniteReturns c) (hslow : Slow c z n A B)
    (hstop : Stops c z n H) (hN_per : N < period H)
    (hdbl : period G = 2 * period H ∧ 2 * period H + N < n) :
    period H + N < n ∧
    (∀ j ≤ period H + N, radius c z n j = reach c z n) ∧
    (∀ j ≤ 2 * N, radius c z n j = reach c z n) := by
  have hlt : period H + N < n := by omega
  have hplat : ∀ j ≤ period H + N, radius c z n j = reach c z n := by
    intro j hj
    have hinh := hstop.inherit hinf hslow.1 (j := j) (by omega)
    calc
      radius c z n j = reach c ((quad c)^[j] z) (n - j) := rfl
      _ = dist c (central H).val := hinh.dist_eq.symm
      _ = reach c z n := hstop.dist_eq
  exact ⟨hlt, hplat, fun j hj => hplat j (by omega)⟩

/-- Original Theorem 3 (Terminal stopping-component asymptotics):
For every c ∈ coreExceptional with InfiniteReturns c, there exists a witness sequence
(n_k, z_k, H_k, H*_k) where H_k stops (z_k, n_k) and H*_k stops ((quad c)^[k] (z_k), n_k - k),
with period (H*_k) ≤ n_k - k, period (H*_k) ≤ period (H_k),
dist c (central H*_k) → infDist c Mᶜ, and
dist c (central H*_k) / dist c (central H_k) → 1. -/
public theorem persistentPairs_terminal_component_asymptotics
    {c : ℂ} (hinf : InfiniteReturns c) (hcore : c ∈ coreExceptional) :
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H Hstar : ℕ → ↑components),
      (∀ k, k < n k ∧ Stops c (z k) (n k) (H k) ∧
        Stops c ((quad c)^[k] (z k)) (n k - k) (Hstar k) ∧
        period (Hstar k) ≤ n k - k ∧
        period (Hstar k) ≤ period (H k) ∧
        dist c (central (H k)).val ≤ dist c (central (Hstar k)).val ∧
        dist c (central (Hstar k)).val ≤ (1 + ((k : ℝ) + 1)⁻¹) * dist c (central (H k)).val) ∧
      Tendsto (fun k => dist c (central (Hstar k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist c (central (Hstar k)).val / dist c (central (H k)).val) atTop (𝓝 1) := by
  obtain ⟨A, B, _, _, n, z, H, _, hspec⟩ := persistentPairs_witness_sequence hinf hcore
  have hex : ∀ k : ℕ, ∃ Hsk : ↑components,
      Stops c ((quad c)^[k] (z k)) (n k - k) Hsk ∧
      period Hsk ≤ n k - k ∧
      period Hsk ≤ period (H k) ∧
      dist c (central (H k)).val ≤ dist c (central Hsk).val ∧
      dist c (central Hsk).val ≤ (1 + ((k : ℝ) + 1)⁻¹) * dist c (central (H k)).val := by
    intro k
    have hslow := (hspec k).2.2.2.1
    have hboth := (hspec k).2.2.2.2.1
    have hstop := (hspec k).2.2.2.2.2.1
    rcases persistentPairs_exact_plateau_or_annular_step_at_N hinf hslow hboth hstop with
      ⟨hper_le, _⟩ | ⟨_, _, _, Hsk, _, hstop_k, hper_lt, hper_nN, hdist_lt, hdist_ub, _⟩
    · have hkn := (hspec k).1
      have hstop_k : Stops c ((quad c)^[k] (z k)) (n k - k) (H k) :=
        hstop.inherit hinf hslow.1 (by omega)
      have hposH : 0 ≤ dist c (central (H k)).val := dist_nonneg
      have hinv_pos : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
      exact ⟨H k, hstop_k, hper_le, le_rfl, le_rfl,
        le_mul_of_one_le_left hposH (by linarith)⟩
    · exact ⟨Hsk, hstop_k, hper_nN, hper_lt.le, hdist_lt.le, hdist_ub⟩
  choose Hstar hHstar using hex
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz_tend : Tendsto z atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) hinv
  have hreach_diff : Tendsto (fun k => reach c (z k) (n k) - Metric.infDist c Mᶜ) atTop (𝓝 0) := by
    refine Ramified.limit (C := fun _ => c) (Z := z) (N := n) ?_ hz_tend
    exact Eventually.of_forall fun k =>
      ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.2.1.1⟩
  have hdistH_tend : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have hreach_tend : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have h1 := hreach_diff.add_const (Metric.infDist c Mᶜ)
      simpa [sub_add_cancel, zero_add] using h1
    have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
      funext fun k => (hspec k).2.2.2.2.2.1.dist_eq
    simpa [heq] using hreach_tend
  have hdistHs_tend : Tendsto (fun k => dist c (central (Hstar k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have h1p : Tendsto (fun k : ℕ => (1 + ((k : ℝ) + 1)⁻¹) * dist c (central (H k)).val) atTop
        (𝓝 ((1 + 0) * Metric.infDist c Mᶜ)) := (tendsto_const_nhds.add hinv).mul hdistH_tend
    rw [add_zero, one_mul] at h1p
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hdistH_tend h1p
      (fun k => (hHstar k).2.2.2.1) (fun k => (hHstar k).2.2.2.2)
  have hratio_tend : Tendsto (fun k => dist c (central (Hstar k)).val / dist c (central (H k)).val)
      atTop (𝓝 1) := by
    have h1p : Tendsto (fun k : ℕ => 1 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h1p
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1p (fun k => ?_) (fun k => ?_)
    · have hposH : 0 < dist c (central (H k)).val := by
        rw [(hspec k).2.2.2.2.2.1.dist_eq]
        exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.2.1.1
      exact (one_le_div hposH).mpr (hHstar k).2.2.2.1
    · have hposH : 0 < dist c (central (H k)).val := by
        rw [(hspec k).2.2.2.2.2.1.dist_eq]
        exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.2.1.1
      exact (div_le_iff₀ hposH).mpr (hHstar k).2.2.2.2
  exact ⟨n, z, H, Hstar,
    fun k => ⟨(hspec k).1, (hspec k).2.2.2.2.2.1, (hHstar k).1, (hHstar k).2.1,
      (hHstar k).2.2.1, (hHstar k).2.2.2.1, (hHstar k).2.2.2.2⟩,
    hdistHs_tend, hratio_tend⟩

/-- Original Theorem 4 (Combined hidden queer-component obstruction):
For every c ∈ Periods.hidden ∩ coreExceptional with InfiniteReturns c, combines:
- 0 < infDist c Mᶜ,
- a ball c R ⊆ Periods.hidden with uniform derivative cap ‖deriv (critical j) c‖ ≤ 4 / R and
  linear response lower bound, AND
- a boundary sphere point w ∈ sphere c (infDist c Mᶜ) approached simultaneously by twin
  diverging-period/score hyperbolic component centers (H_m, G_m). -/
public theorem persistentPairs_hidden_sphere_twin_and_deriv_cap
    {c : ℂ} (hinf : InfiniteReturns c) (hcore : c ∈ coreExceptional) (hh : c ∈ Periods.hidden) :
    0 < Metric.infDist c Mᶜ ∧
    (∃ R : ℝ, 0 < R ∧ ball c R ⊆ Periods.hidden ∧
      (∀ j : ℕ, ‖deriv (critical j) c‖ ≤ 4 / R) ∧
      (∀ n : ℕ, (n : ℝ) / (1 + 4 / R) ≤ ∑ i ∈ Finset.range n, SummableOrbit.response c i)) ∧
    (∃ w ∈ Metric.sphere c (Metric.infDist c Mᶜ),
      ∃ H G : ℕ → ↑components,
        Tendsto (fun m => (central (H m)).val) atTop (𝓝 w) ∧
        Tendsto (fun m => (central (G m)).val) atTop (𝓝 w) ∧
        Tendsto (fun m => period (H m)) atTop atTop ∧
        Tendsto (fun m => period (G m)) atTop atTop ∧
        Tendsto (fun m => score c (H m)) atTop atTop ∧
        Tendsto (fun m => score c (G m)) atTop atTop) := by
  have hpos : 0 < Metric.infDist c Mᶜ := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hh.1
    have hsub : ball c r ⊆ M := hball.trans interior_subset
    have hne : (Mᶜ : Set ℂ).Nonempty := by
      refine ⟨(3 : ℂ), ?_⟩
      rintro ⟨R, hR⟩
      have hcast : ∀ m : ℕ, ((fun x : ℝ => x ^ 2 + 3)^[m] 0 : ℂ) = (fun z : ℂ => z ^ 2 + 3)^[m] 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          push_cast
          rfl
      have hgrow : ∀ m : ℕ, (m : ℝ) ≤ (fun x : ℝ => x ^ 2 + 3)^[m] 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          have hsq : (0 : ℝ) ≤ ((fun x : ℝ => x ^ 2 + 3)^[m] 0 - 1 / 2) ^ 2 := sq_nonneg _
          push_cast
          nlinarith
      obtain ⟨m, hm⟩ := exists_nat_gt R
      have hle := hR m
      rw [← hcast m, Complex.norm_real, Real.norm_eq_abs] at hle
      have hge := hgrow m
      have habs : (m : ℝ) ≤ |(fun x : ℝ => x ^ 2 + 3)^[m] 0| := hge.trans (le_abs_self _)
      linarith
    have hle : r ≤ Metric.infDist c Mᶜ := by
      rw [Metric.le_infDist hne]
      intro x hx
      by_contra hlt
      push Not at hlt
      exact hx (hsub (by simpa [Metric.mem_ball, dist_comm] using hlt))
    exact lt_of_lt_of_le hr hle
  exact ⟨hpos,
    infiniteReturns_hidden_uniform_deriv_and_response hh,
    persistentPairs_interior_sphere_twin_accumulation hinf hcore⟩

/-- Original Theorem 5 (Upgraded remainingBoundary + hidden PersistentPairs measure split):
Unconditionally eliminates interior M \ hidden and reduces volume {c | InfiniteReturns c} = 0
to the remainingBoundary and hidden halves of InfiniteReturns ∩ PersistentPairs. -/
public theorem infiniteReturns_null_iff_remainingBoundary_and_hidden_persistentPairs_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c ∧
      c ∈ interior M ∧ c ∉ Periods.hidden} = 0 ∧
    (volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c ∧
        c ∈ remainingBoundary} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c ∧
        c ∈ Periods.hidden} = 0) := by
  have hinter_out : volume {c : ℂ | Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c ∧
      c ∈ interior M ∧ c ∉ Periods.hidden} = 0 :=
    measure_mono_null (t := {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ interior M ∧ c ∉ Periods.hidden})
      (fun _ hc => ⟨hc.1, hc.2.2.1, hc.2.2.2⟩) infiniteReturns_interior_ae_hidden
  refine ⟨hinter_out, ⟨fun h0 => ⟨measure_mono_null (fun _ hc => hc.1) h0,
      measure_mono_null (fun _ hc => hc.1) h0⟩, ?_⟩⟩
  rintro ⟨hrem0, hhid0⟩
  rw [infiniteReturns_volume_eq_remainingBoundary_add_hidden]
  have hrem_all : volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary} = 0 := by
    refine measure_mono_null (t := {c : ℂ | Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c ∧
      c ∈ remainingBoundary} ∪ {c : ℂ | Ample c}) ?_ (measure_union_null hrem0 Renorm.Landing.all_ample_null)
    rintro c ⟨hinf, hrem⟩
    by_cases hp : FullPull.PersistentPairs c
    · exact Or.inl ⟨hinf, hp, hrem⟩
    · exact Or.inr (FullPull.Gap.coverage_of_no_pairs hinf hp)
  have hhid_all : volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden} = 0 := by
    refine measure_mono_null (t := {c : ℂ | Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c ∧
      c ∈ Periods.hidden} ∪ {c : ℂ | Ample c}) ?_ (measure_union_null hhid0 Renorm.Landing.all_ample_null)
    rintro c ⟨hinf, hh⟩
    by_cases hp : FullPull.PersistentPairs c
    · exact Or.inl ⟨hinf, hp, hh⟩
    · exact Or.inr (FullPull.Gap.coverage_of_no_pairs hinf hp)
  rw [hrem_all, hhid_all, add_zero]

end

end MandelbrotArea.QuadTransferPersistentPairsCascadeHiddenBridge
