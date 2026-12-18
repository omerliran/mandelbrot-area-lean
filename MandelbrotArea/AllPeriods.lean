module

public import MandelbrotArea.Three
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint identity over all periods

All finite-period tests are polynomial conditions in the parameter and
a cycle point. The possibly nonempty part with no attracting cycle is
kept in the identity. No density or full-measure conjecture is assumed.
-/

open Metric Set Filter Function MeasureTheory
open scoped Real Topology Function

namespace MandelbrotArea.Periods

noncomputable section

/-- The orbit state paired with its derivative in the dynamical variable. -/
@[expose] public def orbit (c z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (z, 1)
  | n+1 =>
    let u := orbit c z n
    (quad c u.1, 2 * u.1 * u.2)

public lemma state (c z : ℂ) (n : ℕ) :
    (orbit c z n).1 = (quad c)^[n] z ∧
    HasDerivAt ((quad c)^[n]) (orbit c z n).2 z := by
  induction n with
  | zero => exact ⟨rfl, hasDerivAt_id _⟩
  | succ n ih =>
    simp only [orbit, ih.1, iterate_succ']
    exact ⟨rfl, (quad_deriv c _).comp z ih.2⟩

public lemma continuous_orbit (n : ℕ) :
    Continuous (fun w : ℂ × ℂ ↦ orbit w.1 w.2 n) := by
  induction n with
  | zero => exact continuous_snd.prodMk continuous_const
  | succ n ih =>
    exact ((ih.fst.pow 2).add continuous_fst).prodMk
      ((continuous_const.mul ih.fst).mul ih.snd)

/-- An iterate of order q has an attracting fixed point. This test
also accepts cycles of proper divisors of q. -/
@[expose] public def test (q : ℕ) : Set ℂ :=
  {c | ∃ z, (orbit c z q).1 = z ∧ ‖(orbit c z q).2‖ < 1}

public theorem mem_test {q : ℕ} {c : ℂ} : c ∈ test q ↔ ∃ z, Attracts c z q := by
  constructor
  · rintro ⟨z, e, h⟩
    have hq : 0 < q := by
      by_contra! hq
      simp [Nat.eq_zero_of_le_zero hq, orbit] at h
    exact ⟨z, hq, (state c z q).1.symm.trans e, _, (state c z q).2, h⟩
  · rintro ⟨z, hz⟩
    obtain ⟨μ, d, small⟩ := hz.derivative
    exact ⟨z, (state c z q).1.trans hz.fix, by rwa [(state c z q).2.unique d]⟩

/-- Project a countable union of closed sets. Sigma compactness ensures
that the projection is Borel. -/
public lemma measurable_test (q : ℕ) : MeasurableSet (test q) := by
  let S (n : ℕ) := {w : ℂ × ℂ | (orbit w.1 w.2 q).1 = w.2} ∩
    {w : ℂ × ℂ | ‖(orbit w.1 w.2 q).2‖ ≤ 1 - 1 / ((n : ℝ)+1)}
  have closed (n : ℕ) : IsClosed (S n) :=
    (isClosed_eq (continuous_orbit q).fst continuous_snd).inter
      (isClosed_le (continuous_orbit q).snd.norm continuous_const)
  have eq : test q = Prod.fst '' (⋃ n, S n) := by
    ext c
    constructor
    · rintro ⟨z, hz, hv⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hv)
      refine ⟨(c,z), mem_iUnion.mpr ⟨n, hz, ?_⟩, rfl⟩
      exact le_sub_comm.mpr hn.le
    · rintro ⟨⟨c,z⟩, hw, rfl⟩
      obtain ⟨n, hz, hv⟩ := mem_iUnion.mp hw
      exact ⟨z, hz, lt_of_le_of_lt hv (sub_lt_self _ (by positivity))⟩
  have sig : IsSigmaCompact (⋃ n, S n) := isSigmaCompact_iUnion S fun n ↦
    isSigmaCompact_univ.of_isClosed_subset (closed n) (subset_univ _)
  obtain ⟨K, hK, e⟩ := sig.image continuous_fst
  rw [eq, ← e]
  exact MeasurableSet.iUnion fun i ↦ (hK i).measurableSet

/-- Remove parameters admitted by any smaller positive period. -/
@[expose] public def layer (q : ℕ) := test q \ ⋃ i : ℕ, ⋃ _ : i < q, test i

public lemma mem_layer {q : ℕ} {c : ℂ} :
    c ∈ layer q ↔ c ∈ test q ∧ ∀ i < q, c ∉ test i := by
  simp [layer]

public lemma layer_measurable (q : ℕ) : MeasurableSet (layer q) :=
  (measurable_test q).inter (MeasurableSet.iUnion fun i ↦
    MeasurableSet.iUnion fun _ ↦ measurable_test i).compl

public lemma layer_disjoint : Pairwise (Disjoint on layer) := by
  intro i j ne
  refine Set.disjoint_left.mpr fun c hi hj ↦ ?_
  have a := mem_layer.mp hi
  have b := mem_layer.mp hj
  exact (lt_or_gt_of_ne ne).elim (fun l ↦ b.2 i l a.1) (fun l ↦ a.2 j l b.1)

public lemma test_subset (q : ℕ) : test q ⊆ M := by
  intro c hc
  obtain ⟨z, hz⟩ := mem_test.mp hc
  exact hz.mem

public theorem union_layer : (⋃ q, layer q) = ⋃ q, test q := by
  classical
  ext c
  constructor
  · intro h
    obtain ⟨q, hq⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨q, hq.1⟩
  · intro h
    have ex := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨Nat.find ex, mem_layer.mpr
      ⟨Nat.find_spec ex, fun _ hlt ↦ Nat.find_min ex hlt⟩⟩

/-- The subset of M without an attracting cycle of any period. -/
@[expose] public def exceptional := M \ ⋃ q, test q

public lemma all_subset : (⋃ q, test q) ⊆ M := iUnion_subset test_subset

public lemma M_measurable : MeasurableSet M := by
  rw [M_eq_multibrot]
  exact isCompact_multibrot.measurableSet

public lemma exceptional_measurable : MeasurableSet exceptional :=
  M_measurable.inter (MeasurableSet.iUnion measurable_test).compl

public theorem period_sum :
    HasSum (fun q ↦ volume.real (layer q)) (volume.real M - volume.real exceptional) := by
  have fin : volume (⋃ q, test q) ≠ ⊤ := measure_ne_top_of_subset all_subset Interior.finite_M
  have h := measure_iUnion (μ := volume) layer_disjoint layer_measurable
  rw [union_layer] at h
  have hq (q : ℕ) : volume (layer q) ≠ ⊤ :=
    measure_ne_top_of_subset (sdiff_subset.trans (test_subset q)) Interior.finite_M
  have total : (∑' q, volume (layer q)) ≠ ⊤ := h ▸ fin
  have e : volume.real M - volume.real exceptional = ∑' q, volume.real (layer q) := by
    rw [exceptional, measureReal_sdiff all_subset (MeasurableSet.iUnion measurable_test)
      Interior.finite_M, sub_sub_cancel, measureReal_def, h, ENNReal.tsum_toReal_eq hq]
    rfl
  rw [e]
  exact (ENNReal.summable_toReal total).hasSum

private lemma no_zero (c : ℂ) : c ∉ test 0 := by
  rintro ⟨z, _, small⟩
  simp [orbit] at small

private lemma fixed_in_cardioid {c z : ℂ} {q : ℕ} (h : Attracts c z q) (e : quad c z = z) :
    c ∈ Interior.cardioid := by
  obtain ⟨μ, d, small⟩ := h.derivative
  have dμ := d.unique ((quad_deriv c z).iterate z e q)
  rw [dμ, norm_pow] at small
  refine ⟨2*z, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right]
    apply lt_of_pow_lt_pow_left₀ q zero_le_one
    simpa only [one_pow] using small
  · unfold Interior.parameter
    unfold quad at e
    linear_combination -e

public theorem layer_zero : layer 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun c hc ↦ no_zero c hc.1

public theorem layer_one : layer 1 = Interior.cardioid := by
  ext c
  rw [mem_layer]
  constructor
  · rintro ⟨h, _⟩
    obtain ⟨z, hz⟩ := mem_test.mp h
    exact fixed_in_cardioid hz hz.fix
  · intro h
    refine ⟨mem_test.mpr (Interior.cardioid_attracts h), fun i hi ↦ ?_⟩
    rw [show i = 0 by omega]
    exact no_zero c

private lemma of_test_one {c : ℂ} (h : c ∈ test 1) : c ∈ Interior.cardioid := by
  obtain ⟨z, hz⟩ := mem_test.mp h
  exact fixed_in_cardioid hz hz.fix

public theorem layer_two : layer 2 = Interior.bulb := by
  ext c
  rw [mem_layer]
  constructor
  · rintro ⟨hc, prior⟩
    obtain ⟨z, hz⟩ := mem_test.mp hc
    let w := quad c z
    have f : z^2+c = w := rfl
    have g : w^2+c = z := hz.fix
    have e : (z-w)*(z+w+1) = 0 := by linear_combination f - g
    rcases mul_eq_zero.mp e with eq | eq
    · have h := fixed_in_cardioid hz (sub_eq_zero.mp eq).symm
      exact (prior 1 (by decide) (mem_test.mpr (Interior.cardioid_attracts h))).elim
    have co : w*z = c+1 := by linear_combination z*eq - f - eq
    obtain ⟨μ, d, small⟩ := hz.derivative
    have hμ : μ = 4*(c+1) := by
      rw [d.unique ((quad_deriv c w).comp z (quad_deriv c z))]
      linear_combination 4*co
    rw [hμ, norm_mul, Complex.norm_ofNat] at small
    rw [Interior.bulb, mem_ball, dist_eq_norm, sub_neg_eq_add]
    linarith
  · intro hb
    refine ⟨mem_test.mpr (Interior.bulb_attracts hb), fun i hi hc ↦ ?_⟩
    interval_cases i
    · exact no_zero c hc
    · exact Set.disjoint_left.mp Interior.disjoint_parts (of_test_one hc) hb

public theorem layer_three : layer 3 = Three.region := by
  ext c
  rw [mem_layer]
  constructor
  · rintro ⟨hc, prior⟩
    obtain ⟨z, hz⟩ := mem_test.mp hc
    apply (Three.mem_iff c).mpr
    refine ⟨z, hz, fun e ↦ prior 1 (by decide) ?_⟩
    exact mem_test.mpr (Interior.cardioid_attracts (fixed_in_cardioid hz e))
  · intro ht
    obtain ⟨z, hz, ne⟩ := (Three.mem_iff c).mp ht
    refine ⟨mem_test.mpr ⟨z, hz⟩, fun i hi hc ↦ ?_⟩
    interval_cases i
    · exact no_zero c hc
    · exact Set.disjoint_left.mp Three.disjoint_core ht (Or.inl (of_test_one hc))
    · obtain ⟨y, hy⟩ := mem_test.mp hc
      have h3 : quad c ((quad c)^[2] z) = z := hz.fix
      rw [hy.fixes hz] at h3
      exact ne h3

/-- The total of all remaining periodic contributions converges. -/
public theorem later_sum :
    HasSum (fun n : ℕ ↦ volume.real (layer (n+4)))
      (volume.real M - volume.real exceptional -
        (7*π/16 + ∫ a in Three.domain, ‖2*a+1‖^2)) := by
  have h := (hasSum_nat_add_iff' 4).mpr period_sum
  have e : (∑ i ∈ Finset.range 4, volume.real (layer i)) =
      7*π/16 + ∫ a in Three.domain, ‖2*a+1‖^2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, layer_zero,
      layer_one, layer_two, layer_three, measureReal_empty, Interior.cardioid_area,
      Interior.bulb_area, Three.area]
    ring
  rwa [e] at h

/-- The exterior sum at x=1 plus *all* internal attracting-cycle
areas divided by π equals one less the normalized exceptional area. -/
public theorem balance :
    F 1 + (∑' q, volume.real (layer q)) / π = 1 - volume.real exceptional / π := by
  rw [period_sum.tsum_eq, area_endpoint]
  have h := Real.pi_pos.ne'
  field_simp
  ring

/-- The three classes of unknown contributions to F(1), separated
without a hypothesis about the measure of nonattracting parameters. -/
public theorem F_one :
    F 1 = 9/16 - ((∫ a in Three.domain, ‖2*a+1‖^2) +
      (∑' n : ℕ, volume.real (layer (n+4))) + volume.real exceptional) / π := by
  rw [later_sum.tsum_eq, area_endpoint]
  have h := Real.pi_pos.ne'
  field_simp
  ring

/-- A sum over attracting cycles alone gives the exact answer if and
only if the rest has measure zero. -/
public theorem full_measure_iff :
    F 1 = 1 - (∑' q, volume.real (layer q)) / π ↔ volume exceptional = 0 := by
  have fin : volume exceptional ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset Interior.finite_M
  rw [← measureReal_eq_zero_iff fin, eq_sub_iff_add_eq, balance, sub_eq_self, div_eq_zero_iff]
  exact or_iff_left Real.pi_pos.ne'

end
end MandelbrotArea.Periods
