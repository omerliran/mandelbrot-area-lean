module

public import MandelbrotArea.RegularJulia
public import MandelbrotArea.SummableTransversality
public import MandelbrotArea.ShieldCriterion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Zero planar area for nonrecurrent Julia parameters

Every parameter `c` with `Nonrecurrent c` (bounded critical orbit,
`0 ∈ frontier (body c)`, and `0 ∉ closure (post c)`) has no attracting
periodic orbit and satisfies uniform eventual exponential expansion along
its critical orbit (`Expanding c`). Combining this with
`SummableOrbit.ae_no_expansion` proves that the set of all such
parameters has planar Lebesgue measure zero.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section

open Expansion Julia

namespace Nonrecurrent
variable {c : ℂ} (s : Nonrecurrent c)
include s

/-- A nonrecurrent Julia parameter has no attracting periodic orbit. -/
public lemma mem_exceptional : c ∈ exceptional := by
  refine ⟨s.mem, fun h ↦ ?_⟩
  rw [mem_iUnion] at h
  obtain ⟨q, z, hz, hlt⟩ := h
  have hq : 0 < q := by
    by_contra h0
    have e0 : q = 0 := by omega
    subst e0
    simp [orbit] at hlt
  have e : point c z q = z := by
    simpa only [point, (state c z q).1] using hz
  have hr := s.repels hq e
  exact hr.not_gt (by simpa only [mulAt] using hlt)

/-- The postcritical closure is compact. -/
public lemma post_compact : IsCompact (closure (post c)) :=
  (body_compact s.mem).of_isClosed_subset isClosed_closure
    (s.post_boundary.trans (body_compact s.mem).isClosed.frontier_subset)

omit s in
/-- The postcritical closure is forward-invariant under every iterate. -/
public lemma post_forward {x : ℂ} (hx : x ∈ closure (post c)) (i : ℕ) :
    point c x i ∈ closure (post c) := by
  suffices u : MapsTo (fun z ↦ point c z i) (post c) (post c) from
    u.closure (cont_point c i) hx
  rintro _ ⟨j, rfl⟩
  exact ⟨i + j, by simp only [point, critical_eq, iterate_add_apply]⟩

/-- Uniformly bounded step size for doubling the dynamical derivative on `closure (post c)`. -/
public lemma uniform_step :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ closure (post c),
      ∃ i : ℕ, 0 < i ∧ i ≤ N ∧ 2 < ‖mulAt c x i‖ := by
  let U : ℕ → Set ℂ := fun i ↦ {y : ℂ | 2 < ‖mulAt c y i‖}
  have hU : ∀ i : ℕ, IsOpen (U i) := fun i ↦
    isOpen_lt continuous_const
      ((weight_continuous i).comp (continuous_const.prodMk continuous_id)).norm
  have hcov : closure (post c) ⊆ ⋃ i : ℕ, U (i + 1) := by
    intro x hx
    obtain ⟨i, hi⟩ := s.growth hx 2
    have hi0 : 0 < i := by
      by_contra h0
      have e0 : i = 0 := by omega
      subst e0
      simp [mulAt, orbit] at hi
    exact mem_iUnion.mpr ⟨i - 1, by simpa [U, Nat.sub_add_cancel hi0] using hi⟩
  obtain ⟨F, hF⟩ := s.post_compact.elim_finite_subcover (fun i ↦ U (i + 1)) (fun i ↦ hU (i + 1)) hcov
  refine ⟨max 1 (F.sup (fun i ↦ i + 1)), by positivity, fun x hx ↦ ?_⟩
  obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.mp (hF hx)
  exact ⟨i + 1, Nat.succ_pos i, le_trans (Finset.le_sup (f := fun j ↦ j + 1) hiF) (le_max_right _ _), hxi⟩

/-- Uniform geometric lower bound for finite-step derivatives along `closure (post c)`. -/
public lemma post_norm_lower :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ x ∈ closure (post c), ∀ j : ℕ, m ^ j ≤ ‖mulAt c x j‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 s.away
  have hdist : ∀ x ∈ closure (post c), δ ≤ ‖x‖ := by
    intro x hx
    by_contra hlt
    exact hball (by simpa [mem_ball, dist_zero_right] using not_le.mp hlt) hx
  refine ⟨min 1 (2 * δ), lt_min zero_lt_one (by positivity), min_le_left _ _, fun x hx j ↦ ?_⟩
  induction j with
  | zero => simp [mulAt, orbit]
  | succ j ih =>
    rw [mulAt_step, norm_mul, norm_mul, Complex.norm_ofNat, pow_succ']
    have hpt := hdist _ (post_forward hx j)
    have hm : min 1 (2 * δ) ≤ 2 * ‖point c x j‖ := (min_le_right _ _).trans (by linarith)
    have hnonneg : 0 ≤ min 1 (2 * δ) := le_of_lt (lt_min zero_lt_one (by positivity))
    calc
      min 1 (2 * δ) * min 1 (2 * δ) ^ j
          ≤ (2 * ‖point c x j‖) * ‖mulAt c x j‖ :=
        mul_le_mul hm ih (pow_nonneg hnonneg j) (by positivity)
      _ = 2 * ‖point c x j‖ * ‖mulAt c x j‖ := rfl

/-- Every nonrecurrent Julia parameter is eventually exponentially expanding along
its critical orbit. -/
public theorem expanding : Expanding c := by
  obtain ⟨N, hN, hstep⟩ := s.uniform_step
  obtain ⟨m, hm0, hm1, hm⟩ := s.post_norm_lower
  have hcrit : ∀ n : ℕ, critical n c ∈ closure (post c) :=
    fun n ↦ subset_closure ⟨n, rfl⟩
  let stepOf : ℕ → ℕ := fun n ↦ (hstep (critical n c) (hcrit n)).choose
  have hstep_pos : ∀ n, 0 < stepOf n := fun n ↦ (hstep (critical n c) (hcrit n)).choose_spec.1
  have hstep_le : ∀ n, stepOf n ≤ N := fun n ↦ (hstep (critical n c) (hcrit n)).choose_spec.2.1
  have hstep_gt : ∀ n, 2 < ‖mulAt c (critical n c) (stepOf n)‖ :=
    fun n ↦ (hstep (critical n c) (hcrit n)).choose_spec.2.2
  let jump : ℕ → ℕ := Nat.rec 0 (fun _ t ↦ t + stepOf t)
  have hjump_zero : jump 0 = 0 := rfl
  have hjump_succ : ∀ k, jump (k + 1) = jump k + stepOf (jump k) := fun _ ↦ rfl
  have hjump_strict : StrictMono jump := strictMono_nat_of_lt_succ fun k ↦ by
    have hp := hstep_pos (jump k)
    rw [hjump_succ]
    omega
  have hjump_le : ∀ k, jump k ≤ k * N := by
    intro k
    induction k with
    | zero => simp [hjump_zero]
    | succ k ih =>
      rw [hjump_succ, Nat.succ_mul]
      exact Nat.add_le_add ih (hstep_le (jump k))
  have hjump_grow : ∀ k, (2 : ℝ) ^ k ≤ ‖dyn c (jump k)‖ := by
    intro k
    induction k with
    | zero => simp [hjump_zero, dyn, orbit]
    | succ k ih =>
      have heq : dyn c (jump (k + 1)) =
          mulAt c (critical (jump k) c) (stepOf (jump k)) * dyn c (jump k) := by
        rw [hjump_succ, add_comm]
        have hwa := NeutralCycle.weight_add c c (stepOf (jump k)) (jump k)
        simpa only [dyn, mulAt, point, critical_eq] using hwa
      rw [heq, norm_mul, pow_succ']
      exact mul_le_mul (hstep_gt (jump k)).le ih (by positivity) (norm_nonneg _)
  let b : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (2 * (N : ℝ)))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity)
  have hbpow : b ^ (2 * N) = 2 := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (1 : ℝ) / (2 * (N : ℝ)) * ((2 * N : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [hmul, Real.rpow_one]
  refine ⟨b, hb, ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ b ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb
  filter_upwards [htend.eventually_ge_atTop (2 / m ^ N)] with n hn
  have hex : ∃ k : ℕ, jump k ≤ n ∧ n < jump (k + 1) := by
    clear hn
    induction n with
    | zero =>
      refine ⟨0, by simp [hjump_zero], ?_⟩
      have hp := hstep_pos 0
      rw [hjump_succ, hjump_zero]
      omega
    | succ m ih =>
      obtain ⟨k, hkl, hku⟩ := ih
      by_cases hlt : m + 1 < jump (k + 1)
      · exact ⟨k, by omega, hlt⟩
      · refine ⟨k + 1, by omega, ?_⟩
        have hlt2 := hjump_strict (show k + 1 < k + 1 + 1 by omega)
        omega
  obtain ⟨k, hk_le, hk_lt⟩ := hex
  have hdiff_le : n - jump k ≤ N := by
    have h1 : jump (k + 1) - jump k = stepOf (jump k) := by rw [hjump_succ]; omega
    have h2 : n - jump k ≤ jump (k + 1) - jump k := by omega
    exact h2.trans (h1 ▸ hstep_le (jump k))
  have hn_le : n ≤ (k + 1) * N := le_trans hk_lt.le (hjump_le (k + 1))
  have hdyn_eq : dyn c n = mulAt c (critical (jump k) c) (n - jump k) * dyn c (jump k) := by
    have hwa := NeutralCycle.weight_add c c (n - jump k) (jump k)
    rw [Nat.sub_add_cancel hk_le] at hwa
    simpa only [dyn, mulAt, point, critical_eq] using hwa
  have hdyn_lb : m ^ N * (2 : ℝ) ^ k ≤ ‖dyn c n‖ := by
    rw [hdyn_eq, norm_mul]
    have hm_mono : m ^ N ≤ m ^ (n - jump k) :=
      pow_le_pow_of_le_one hm0.le hm1 hdiff_le
    exact mul_le_mul (hm_mono.trans (hm _ (hcrit (jump k)) (n - jump k)))
      (hjump_grow k) (by positivity) (norm_nonneg _)
  have hb2n : b ^ n * b ^ n ≤ 2 * (2 : ℝ) ^ k := by
    have h1 : b ^ n * b ^ n = b ^ (2 * n) := by rw [← pow_add, two_mul]
    have h2 : 2 * n ≤ (2 * N) * (k + 1) := by nlinarith
    have h3 : b ^ (2 * n) ≤ b ^ ((2 * N) * (k + 1)) :=
      pow_le_pow_right₀ hb.le h2
    rw [show b ^ ((2 * N) * (k + 1)) = (b ^ (2 * N)) ^ (k + 1) from pow_mul _ _ _, hbpow, pow_succ'] at h3
    linarith
  have hfactor : 1 ≤ m ^ N / 2 * b ^ n := by
    have hmN : 0 < m ^ N := pow_pos hm0 N
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ m ^ N / 2 by positivity)
    have hsimp : m ^ N / 2 * (2 / m ^ N) = 1 := by field_simp
    linarith
  have hbn0 : 0 ≤ b ^ n := pow_nonneg (zero_lt_one.trans hb).le n
  have hchain : b ^ n ≤ m ^ N * (2 : ℝ) ^ k := by
    calc
      b ^ n = 1 * b ^ n := (one_mul _).symm
      _ ≤ (m ^ N / 2 * b ^ n) * b ^ n := mul_le_mul_of_nonneg_right hfactor hbn0
      _ = m ^ N / 2 * (b ^ n * b ^ n) := by ring
      _ ≤ m ^ N / 2 * (2 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hb2n (by positivity)
      _ = m ^ N * (2 : ℝ) ^ k := by ring
  exact hchain.trans hdyn_lb

end Nonrecurrent

/-- The set of all nonrecurrent Julia parameters has planar Lebesgue measure zero. -/
public theorem nonrecurrent_null :
    volume {c : ℂ | Nonrecurrent c} = 0 := by
  have h0 : volume ({c : ℂ | Expanding c} ∩ exceptional) = 0 := by
    have hae : volume.restrict exceptional {c : ℂ | Expanding c} = 0 := by
      simpa only [ae_iff, not_not] using SummableOrbit.ae_no_expansion
    rwa [Measure.restrict_apply' exceptional_measurable] at hae
  have hsub : {c : ℂ | Nonrecurrent c} ⊆ {c : ℂ | Expanding c} ∩ exceptional :=
    fun c hc ↦ ⟨hc.expanding, hc.mem_exceptional⟩
  exact measure_mono_null hsub h0

/-- Shield-criterion corollary: for any clearance `δ > 0`, parameters in `M` whose
critical orbit stays at distance at least `δ` from `0` and that admit an escaping point
within `criterion.choose * δ²` of `c` have planar Lebesgue measure zero. -/
public theorem shield_null {δ : ℝ} (hδ : 0 < δ) :
    volume {c : ℂ | c ∈ M ∧ (∀ i, δ ≤ ‖critical i c‖) ∧
      ∃ z, dist z c ≤ criterion.choose * δ ^ 2 ∧ z ∉ body c} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) nonrecurrent_null
  rcases hc with ⟨hm, hcl, hz⟩
  exact (criterion.choose_spec.2 c hm δ hδ hcl).mpr hz

/-- Almost every parameter in `M` whose critical point lies on the Julia set has a
recurrent critical orbit (`0 ∈ closure (post c)`). -/
public theorem ae_recurrent_of_julia :
    ∀ᵐ c : ℂ ∂volume, c ∈ M → (0 : ℂ) ∈ frontier (body c) → (0 : ℂ) ∈ closure (post c) := by
  rw [ae_iff]
  refine measure_mono_null (fun c hc ↦ ?_) nonrecurrent_null
  by_contra hnr
  apply hc
  intro hm hj
  by_contra haw
  exact hnr ⟨hm, hj, haw⟩

end
end MandelbrotArea.Periods.Renorm.Recurrence
