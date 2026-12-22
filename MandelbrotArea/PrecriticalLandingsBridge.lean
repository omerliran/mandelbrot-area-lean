module

public import MandelbrotArea.RimReturnGapFactorUniform
public import MandelbrotArea.AreaDisks
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Precritical Landings Bridge and Infinite-Returns Nullity Reductions

Connects the uniform precritical return theorem
`MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.uniform`
to the exact `PrecriticalLandings` predicate of swarm goal `goal:c54b1e8f`,
proves that precritical landings automatically occur at unbounded depths,
and packages the exact Lebesgue-measure reductions for
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0`.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

open Renorm

/-- A precritical landing with no earlier visit closer by a factor `B`.
Matches the formal context of swarm goal `goal:c54b1e8f`. -/
@[expose] public def PrecriticalLandings (c : ℂ) (A B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (z : ℂ) (m : ℕ), 0 < ‖z‖ ∧ ‖z‖ < ε ∧ 0 < m ∧
    (quad c)^[m] z = 0 ∧ ‖deriv ((quad c)^[m]) z‖ ≤ A ∧
    ∀ i < m, ‖z‖ ≤ B * ‖(quad c)^[i] z‖

public lemma PrecriticalLandings.mono {c : ℂ} {A A' B B' : ℝ}
    (h : PrecriticalLandings c A B) (hA : A ≤ A') (hB : B ≤ B') :
    PrecriticalLandings c A' B' := by
  intro ε hε
  obtain ⟨z, m, hz0, hzε, hm, hzero, hderiv, hcomp⟩ := h ε hε
  refine ⟨z, m, hz0, hzε, hm, hzero, hderiv.trans hA, fun i hi ↦ ?_⟩
  exact (hcomp i hi).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

private lemma quad_iterate_escape (c : ℂ) :
    ∀ m : ℕ, ∀ z : ℂ, 2 + ‖c‖ ≤ ‖z‖ → 2 + ‖c‖ ≤ ‖(quad c)^[m] z‖ := by
  intro m
  induction m with
  | zero => intro z hz; simpa using hz
  | succ m ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    have hprev : 2 + ‖c‖ ≤ ‖(quad c)^[m] z‖ := ih z hz
    have hge2 : (2 : ℝ) ≤ ‖(quad c)^[m] z‖ := by linarith [norm_nonneg c]
    have hsq : 2 * ‖(quad c)^[m] z‖ ≤ ‖(quad c)^[m] z‖ ^ 2 := by nlinarith
    have htri : ‖(quad c)^[m] z‖ ^ 2 - ‖c‖ ≤ ‖((quad c)^[m] z) ^ 2 + c‖ := by
      have h1 := norm_add_le (((quad c)^[m] z) ^ 2 + c) (-c)
      rw [add_neg_cancel_right, norm_pow, norm_neg] at h1
      linarith
    change 2 + ‖c‖ ≤ ‖((quad c)^[m] z) ^ 2 + c‖
    linarith

private lemma quad_iterate_analytic (c : ℂ) (m : ℕ) :
    AnalyticOnNhd ℂ ((quad c)^[m]) univ := by
  induction m with
  | zero => exact analyticOnNhd_id
  | succ m ih =>
    have hstep : (quad c)^[m + 1] = fun z ↦ ((quad c)^[m] z) ^ 2 + c := by
      funext z
      rw [Function.iterate_succ_apply']
      rfl
    rw [hstep]
    exact (ih.pow 2).add analyticOnNhd_const

private lemma quad_iterate_eventually_ne_zero_nhdsWithin (c : ℂ) (m : ℕ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (quad c)^[m] z ≠ 0 := by
  have hana : AnalyticOnNhd ℂ ((quad c)^[m]) univ := quad_iterate_analytic c m
  rcases (hana 0 (mem_univ 0)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have hall : EqOn ((quad c)^[m]) 0 univ :=
      hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hzero
    let w : ℂ := ((2 + ‖c‖ : ℝ) : ℂ)
    have hw_norm : 2 + ‖c‖ ≤ ‖w‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpos : 2 + ‖c‖ ≤ ‖(quad c)^[m] w‖ := quad_iterate_escape c m w hw_norm
    have h0 : (quad c)^[m] w = 0 := hall (mem_univ w)
    rw [h0, norm_zero] at hpos
    linarith [norm_nonneg c]
  · exact hne

private lemma exists_radius_no_nonzero_root_le (c : ℂ) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ m ≤ N, ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → (quad c)^[m] z ≠ 0 := by
  induction N with
  | zero =>
    refine ⟨1, one_pos, fun m hm z hz0 _ ↦ ?_⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    simpa [norm_pos_iff] using hz0
  | succ N ih =>
    obtain ⟨r₁, hr₁, hle⟩ := ih
    have hne := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (quad_iterate_eventually_ne_zero_nhdsWithin c (N + 1)))
    obtain ⟨r₂, hr₂, hr₂_ne⟩ := hne
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun m hm z hz0 hzr ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hle m (Nat.lt_succ_iff.mp hlt) z hz0 (lt_of_lt_of_le hzr (min_le_left _ _))
    · have hz_dist : dist z (0 : ℂ) < r₂ := by
        rw [dist_zero_right]
        exact lt_of_lt_of_le hzr (min_le_right _ _)
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
      exact hr₂_ne hz_dist hz_ne

/-- Precritical landings automatically occur at arbitrarily large depths `m`,
because only finitely many nonzero preimages of `0` exist up to any fixed depth `N`. -/
public theorem PrecriticalLandings.unbounded_depth {c : ℂ} {A B : ℝ}
    (h : PrecriticalLandings c A B) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℂ) (m : ℕ), N < m ∧ 0 < ‖z‖ ∧ ‖z‖ < ε ∧
      (quad c)^[m] z = 0 ∧ ‖deriv ((quad c)^[m]) z‖ ≤ A ∧
      ∀ i < m, ‖z‖ ≤ B * ‖(quad c)^[i] z‖ := by
  obtain ⟨r, hr, hno⟩ := exists_radius_no_nonzero_root_le c N
  obtain ⟨z, m, hz0, hzmin, _, hzero, hderiv, hcomp⟩ := h (min ε r) (lt_min hε hr)
  have hm_gt : N < m := by
    by_contra hle
    exact hno m (Nat.le_of_not_lt hle) z hz0 (lt_of_lt_of_le hzmin (min_le_right _ _)) hzero
  exact ⟨z, m, hm_gt, hz0, lt_of_lt_of_le hzmin (min_le_left _ _), hzero, hderiv, hcomp⟩

/-- Exact first conjunct of swarm goal `goal:c54b1e8f`: for every comparison factor `B > 1`,
there is a uniform derivative bound `A > 0` such that every infinitely renormalizable
parameter satisfies `PrecriticalLandings c A B`. -/
public theorem precriticalLandings_uniform :
    ∀ B : ℝ, 1 < B → ∃ A : ℝ, 0 < A ∧ ∀ c : ℂ,
      Renorm.InfiniteReturns c → PrecriticalLandings c A B := by
  intro B hB
  obtain ⟨A, hA, hunif⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Factor.uniform hB
  refine ⟨A, hA, fun c hc ε hε ↦ ?_⟩
  obtain ⟨m, hm, z, hzε, hslow⟩ := hunif c hc ε hε
  obtain ⟨hzero, hcomp, hmul⟩ := hslow
  have hz_ne : z ≠ 0 := by
    intro hz0
    subst hz0
    have hcrit : critical (m - 1) c = 0 := by
      rw [critical_eq]
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      rw [hm1, Function.iterate_succ_apply] at hzero
      simpa [quad] using hzero
    exact hc.no_center (m - 1) hcrit
  have hderiv : deriv ((quad c)^[m]) z = mulAt c z m := (state c z m).2.deriv
  refine ⟨z, m, norm_pos_iff.mpr hz_ne, hzε, hm, hzero, ?_, hcomp⟩
  rwa [hderiv]

/-- The ample subset of `InfiniteReturns` has planar Lebesgue measure zero. -/
public theorem infiniteReturns_ample_null :
    volume {c : ℂ | InfiniteReturns c ∧ Ample c} = 0 :=
  measure_mono_null (fun _ h ↦ And.intro h.1.exceptional_mem.1 h.2) ample_null

/-- The planar Lebesgue measure of `InfiniteReturns` is concentrated on non-ample parameters. -/
public theorem infiniteReturns_volume_eq_nonAmple :
    volume {c : ℂ | InfiniteReturns c} =
      volume {c : ℂ | InfiniteReturns c ∧ ¬ Ample c} := by
  apply le_antisymm
  · calc
      volume {c : ℂ | InfiniteReturns c}
          ≤ volume ({c : ℂ | InfiniteReturns c ∧ Ample c} ∪
              {c : ℂ | InfiniteReturns c ∧ ¬ Ample c}) := by
            apply measure_mono
            intro c hc
            by_cases ha : Ample c
            · exact Or.inl ⟨hc, ha⟩
            · exact Or.inr ⟨hc, ha⟩
      _ ≤ volume {c : ℂ | InfiniteReturns c ∧ Ample c} +
            volume {c : ℂ | InfiniteReturns c ∧ ¬ Ample c} := measure_union_le _ _
      _ = volume {c : ℂ | InfiniteReturns c ∧ ¬ Ample c} := by
            rw [infiniteReturns_ample_null, zero_add]
  · exact measure_mono (fun _ h ↦ h.1)

/-- Nullity of `InfiniteReturns` reduces to nullity of its non-ample subset. -/
public theorem infiniteReturns_null_iff_nonAmple_null :
    volume {c : ℂ | InfiniteReturns c} = 0 ↔
      volume {c : ℂ | InfiniteReturns c ∧ ¬ Ample c} = 0 := by
  rw [infiniteReturns_volume_eq_nonAmple]

/-- Using `Factor.synchronized`, nullity of `InfiniteReturns` reduces to nullity of
synchronized non-ample parameters for a single absolute derivative bound `A > 0`. -/
public theorem infiniteReturns_null_of_synchronized_null :
    ∃ A : ℝ, 0 < A ∧
      (volume {c : ℂ | InfiniteReturns c ∧ Ramified.Landing.Synchronized c A} = 0 →
        volume {c : ℂ | InfiniteReturns c} = 0) := by
  obtain ⟨A, hA, hsync⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Factor.synchronized
  refine ⟨A, hA, fun hnull ↦ ?_⟩
  rw [infiniteReturns_null_iff_nonAmple_null]
  exact measure_mono_null (fun c h ↦ And.intro h.1 (hsync c h.1 h.2)) hnull

/-- Any infinitely renormalizable parameter with infinitely many `Ramified.Contact`
witnesses alongside its uniform `Slow` precritical landings lies in `Ample`, so the
set of such parameters has planar Lebesgue measure zero. -/
public theorem infiniteReturns_contact_null {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n in atTop, ∃ z, Ramified.Slow c z n A B ∧ Ramified.Contact c z n} = 0 := by
  refine measure_mono_null (fun _ h ↦ ?_) infiniteReturns_ample_null
  exact And.intro h.1 (Ramified.criterion h.1.exceptional_mem.2 hA hB h.2)

end
end MandelbrotArea.Periods
