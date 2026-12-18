module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quasiconformal area-density functional and laminar nullity criteria

Implements the measure-theoretic and analytic core of Avila–Moreira
(arXiv:math/0306156, Appendix B, Lemmas B.2–B.5, Remark B.3, and the
parapuzzle density-elimination step of Theorem B.1):

* `areaRatio Z U` and the supremum area-density functional `areaDensity H Z U`
  over a family `H` of planar maps (abstracting `γ`-quasiconformal maps).
* Appendix B.3(1): subpartition product bound `areaDensity_subpartition`.
* Appendix B.3(2): complementary split bound `areaDensity_split`.
* Lemma B.5: uniform bound `< 1` from a summable sequence of central losses
  `uniform_bound_lt_one`.
* Remark B.3: decay `αₙ → 0` from `tendsto_zero_of_decay`.
* Theorem B.1 final step: laminar parameter-partition density elimination
  `null_of_laminar_density_lt_one`.
* Lemma B.2: laminar Borel–Cantelli nullity for infinitely many central cascades
  `laminar_borel_cantelli_null`.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

/-- Planar Lebesgue area ratio `|Z ∩ U| / |U|`. -/
@[expose] public def areaRatio (Z U : Set ℂ) : ℝ :=
  (volume (Z ∩ U)).toReal / (volume U).toReal

public lemma areaRatio_nonneg (Z U : Set ℂ) : 0 ≤ areaRatio Z U :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

public lemma areaRatio_le_one (Z U : Set ℂ) : areaRatio Z U ≤ 1 := by
  unfold areaRatio
  by_cases h0 : (volume U).toReal = 0
  · simp [h0]
  · have hpos : 0 < (volume U).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    have hfin : volume U ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.toReal_top] at h0
      exact h0 rfl
    rw [div_le_one hpos]
    exact ENNReal.toReal_mono hfin (measure_mono inter_subset_right)

public lemma areaRatio_mono {Z₁ Z₂ U : Set ℂ} (hZ : Z₁ ⊆ Z₂) (hfin : volume U ≠ ⊤) :
    areaRatio Z₁ U ≤ areaRatio Z₂ U := by
  unfold areaRatio
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right))
    (measure_mono (inter_subset_inter_left U hZ))

public lemma areaRatio_empty (U : Set ℂ) : areaRatio ∅ U = 0 := by
  simp [areaRatio]

public lemma areaRatio_self {U : Set ℂ} (hpos : 0 < volume U) (hfin : volume U ≠ ⊤) :
    areaRatio U U = 1 := by
  unfold areaRatio
  rw [inter_self, div_self]
  exact (ENNReal.toReal_pos hpos.ne' hfin).ne'

/-- Supremum area-density `c_H(Z | U) = sup_{h ∈ H} |h(Z ∩ U)| / |h(U)|` over
maps `h ∈ H` whose image `h(U)` has positive finite planar Lebesgue measure. -/
@[expose] public def areaDensity (H : Set (ℂ → ℂ)) (Z U : Set ℂ) : ℝ :=
  sSup {r : ℝ | ∃ h ∈ H, 0 < volume (h '' U) ∧ volume (h '' U) ≠ ⊤ ∧
    r = areaRatio (h '' (Z ∩ U)) (h '' U)}

public lemma areaDensity_bddAbove (H : Set (ℂ → ℂ)) (Z U : Set ℂ) :
    BddAbove {r : ℝ | ∃ h ∈ H, 0 < volume (h '' U) ∧ volume (h '' U) ≠ ⊤ ∧
      r = areaRatio (h '' (Z ∩ U)) (h '' U)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨h, _, _, _, rfl⟩
  exact areaRatio_le_one _ _

public lemma areaDensity_nonneg (H : Set (ℂ → ℂ)) (Z U : Set ℂ) :
    0 ≤ areaDensity H Z U := by
  unfold areaDensity
  by_cases hne : ({r : ℝ | ∃ h ∈ H, 0 < volume (h '' U) ∧ volume (h '' U) ≠ ⊤ ∧
      r = areaRatio (h '' (Z ∩ U)) (h '' U)}).Nonempty
  · obtain ⟨r, hr⟩ := hne
    rcases hr with ⟨h, _, _, _, rfl⟩
    exact (areaRatio_nonneg _ _).trans (le_csSup (areaDensity_bddAbove H Z U) ⟨h, by tauto⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

public lemma areaDensity_le_one (H : Set (ℂ → ℂ)) (Z U : Set ℂ) :
    areaDensity H Z U ≤ 1 := by
  unfold areaDensity
  by_cases hne : ({r : ℝ | ∃ h ∈ H, 0 < volume (h '' U) ∧ volume (h '' U) ≠ ⊤ ∧
      r = areaRatio (h '' (Z ∩ U)) (h '' U)}).Nonempty
  · exact csSup_le hne fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ areaRatio_le_one _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

public lemma le_areaDensity {H : Set (ℂ → ℂ)} {Z U : Set ℂ} {h : ℂ → ℂ}
    (hh : h ∈ H) (hpos : 0 < volume (h '' U)) (hfin : volume (h '' U) ≠ ⊤) :
    areaRatio (h '' (Z ∩ U)) (h '' U) ≤ areaDensity H Z U :=
  le_csSup (areaDensity_bddAbove H Z U) ⟨h, hh, hpos, hfin, rfl⟩

public lemma areaDensity_mono_set {H : Set (ℂ → ℂ)} {Z₁ Z₂ U : Set ℂ} (hZ : Z₁ ⊆ Z₂) :
    areaDensity H Z₁ U ≤ areaDensity H Z₂ U := by
  unfold areaDensity
  by_cases hne : ({r : ℝ | ∃ h ∈ H, 0 < volume (h '' U) ∧ volume (h '' U) ≠ ⊤ ∧
      r = areaRatio (h '' (Z₁ ∩ U)) (h '' U)}).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨h, hh, hpos, hfin, rfl⟩
    have hsub : h '' (Z₁ ∩ U) ⊆ h '' (Z₂ ∩ U) := image_mono (inter_subset_inter_left U hZ)
    exact (areaRatio_mono hsub hfin).trans (le_areaDensity hh hpos hfin)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact areaDensity_nonneg H Z₂ U

public lemma areaDensity_empty (H : Set (ℂ → ℂ)) (U : Set ℂ) :
    areaDensity H ∅ U = 0 := by
  apply le_antisymm _ (areaDensity_nonneg H ∅ U)
  unfold areaDensity
  by_cases hne : ({r : ℝ | ∃ h ∈ H, 0 < volume (h '' U) ∧ volume (h '' U) ≠ ⊤ ∧
      r = areaRatio (h '' (∅ ∩ U)) (h '' U)}).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨h, _, _, _, rfl⟩
    simp [areaRatio]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Measure inequality form of `areaDensity`: for any `h ∈ H` with `volume (h '' U) ≠ ⊤`,
`volume (h '' (Z ∩ U)) ≤ ofReal (areaDensity H Z U) * volume (h '' U)`. -/
public lemma measure_image_inter_le_areaDensity {H : Set (ℂ → ℂ)} {Z U : Set ℂ} {h : ℂ → ℂ}
    (hh : h ∈ H) (hfin : volume (h '' U) ≠ ⊤) :
    volume (h '' (Z ∩ U)) ≤ ENNReal.ofReal (areaDensity H Z U) * volume (h '' U) := by
  by_cases h0 : volume (h '' U) = 0
  · have hsub : h '' (Z ∩ U) ⊆ h '' U := image_mono inter_subset_right
    have hz : volume (h '' (Z ∩ U)) = 0 := measure_mono_null hsub h0
    simp [hz, h0]
  · have hpos : 0 < volume (h '' U) := pos_iff_ne_zero.mpr h0
    have hle := le_areaDensity (Z := Z) hh hpos hfin
    have hfinZ : volume (h '' (Z ∩ U)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (image_mono inter_subset_right))
    have hinter : h '' (Z ∩ U) ∩ h '' U = h '' (Z ∩ U) :=
      inter_eq_left.mpr (image_mono inter_subset_right)
    have hposR : 0 < (volume (h '' U)).toReal := ENNReal.toReal_pos h0 hfin
    have hratio : (volume (h '' (Z ∩ U))).toReal ≤
        areaDensity H Z U * (volume (h '' U)).toReal := by
      rw [areaRatio, hinter, div_le_iff₀ hposR] at hle
      exact hle
    rw [← ENNReal.ofReal_toReal hfinZ, ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul (areaDensity_nonneg H Z U)]
    exact ENNReal.ofReal_le_ofReal hratio

/-- Avila–Moreira Appendix B.3(1): subpartition product bound.
If `V j ⊆ U` are pairwise disjoint and `Z ⊆ ⋃ j, V j`, and every `h ∈ H` is injective on `U`
and sends each `V j` to a measurable set, then `c_H(Z | U) ≤ M * c_H(⋃ j, V j | U)`
whenever `∀ j, c_H(Z | V j) ≤ M`. -/
public theorem areaDensity_subpartition {H : Set (ℂ → ℂ)} {Z U : Set ℂ} {V : ℕ → Set ℂ}
    {M : ℝ} (hM : 0 ≤ M)
    (hVsub : ∀ j, V j ⊆ U)
    (hVdisj : Pairwise (Disjoint on V))
    (hZ : Z ⊆ ⋃ j, V j)
    (hinj : ∀ h ∈ H, InjOn h U)
    (hmeas : ∀ h ∈ H, ∀ j, MeasurableSet (h '' V j))
    (hbound : ∀ j, areaDensity H Z (V j) ≤ M) :
    areaDensity H Z U ≤ M * areaDensity H (⋃ j, V j) U := by
  unfold areaDensity
  by_cases hne : ({r : ℝ | ∃ h ∈ H, 0 < volume (h '' U) ∧ volume (h '' U) ≠ ⊤ ∧
      r = areaRatio (h '' (Z ∩ U)) (h '' U)}).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨h, hh, hpos, hfin, rfl⟩
    have hZeq : Z ∩ U = ⋃ j, Z ∩ V j := by
      ext x
      simp only [mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨hxZ, _⟩ ↦ let ⟨j, hj⟩ := mem_iUnion.mp (hZ hxZ); ⟨j, hxZ, hj⟩,
        fun ⟨j, hxZ, hj⟩ ↦ ⟨hxZ, hVsub j hj⟩⟩
    have himgDisj : Pairwise (Disjoint on fun j ↦ h '' V j) := by
      intro i j hij
      change Disjoint (h '' V i) (h '' V j)
      rw [Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have hx : x₁ = x₂ := hinj h hh (hVsub i hx₁) (hVsub j hx₂) heq.symm
      exact Set.disjoint_left.mp (hVdisj hij) hx₁ (hx ▸ hx₂)
    have hsum : volume (h '' (Z ∩ U)) ≤
        ENNReal.ofReal M * volume (h '' ((⋃ j, V j) ∩ U)) := by
      calc volume (h '' (Z ∩ U))
          = volume (⋃ j, h '' (Z ∩ V j)) := by rw [hZeq, image_iUnion]
        _ ≤ ∑' j, volume (h '' (Z ∩ V j)) := measure_iUnion_le _
        _ ≤ ∑' j, ENNReal.ofReal M * volume (h '' V j) := by
            refine ENNReal.tsum_le_tsum fun j ↦ ?_
            have hfinj : volume (h '' V j) ≠ ⊤ :=
              ne_top_of_le_ne_top hfin (measure_mono (image_mono (hVsub j)))
            calc volume (h '' (Z ∩ V j))
                ≤ ENNReal.ofReal (areaDensity H Z (V j)) * volume (h '' V j) :=
                  measure_image_inter_le_areaDensity hh hfinj
              _ ≤ ENNReal.ofReal M * volume (h '' V j) := by
                  gcongr
                  exact hbound j
        _ = ENNReal.ofReal M * ∑' j, volume (h '' V j) := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal M * volume (⋃ j, h '' V j) := by
            rw [measure_iUnion himgDisj (hmeas h hh)]
        _ = ENNReal.ofReal M * volume (h '' ((⋃ j, V j) ∩ U)) := by
            rw [inter_eq_left.mpr (iUnion_subset hVsub), image_iUnion]
    have hfinV : volume (h '' ((⋃ j, V j) ∩ U)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (image_mono inter_subset_right))
    have htoReal : (volume (h '' (Z ∩ U))).toReal ≤
        M * (volume (h '' ((⋃ j, V j) ∩ U))).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinV) hsum
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at h1
      exact h1
    have hleV : areaRatio (h '' ((⋃ j, V j) ∩ U)) (h '' U) ≤
        areaDensity H (⋃ j, V j) U := le_areaDensity hh hpos hfin
    have hinterZ : h '' (Z ∩ U) ∩ h '' U = h '' (Z ∩ U) :=
      inter_eq_left.mpr (image_mono inter_subset_right)
    have hinterV : h '' ((⋃ j, V j) ∩ U) ∩ h '' U = h '' ((⋃ j, V j) ∩ U) :=
      inter_eq_left.mpr (image_mono inter_subset_right)
    calc areaRatio (h '' (Z ∩ U)) (h '' U)
        = (volume (h '' (Z ∩ U))).toReal / (volume (h '' U)).toReal := by
          rw [areaRatio, hinterZ]
      _ ≤ (M * (volume (h '' ((⋃ j, V j) ∩ U))).toReal) / (volume (h '' U)).toReal := by
          gcongr
      _ = M * areaRatio (h '' ((⋃ j, V j) ∩ U)) (h '' U) := by
          rw [areaRatio, hinterV, mul_div_assoc]
      _ ≤ M * areaDensity H (⋃ j, V j) U := mul_le_mul_of_nonneg_left hleV hM
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact mul_nonneg hM (areaDensity_nonneg H _ U)

/-- Avila–Moreira Appendix B.3(2): complementary split bound.
If `A, B ⊆ U` are disjoint and `Z ⊆ A ∪ B`, and every `h ∈ H` is injective on `U`
and sends `B` to a measurable set, then
`c_H(Z | U) ≤ c_H(A | U) + (1 - c_H(A | U)) * c_H(Z | B)`. -/
public theorem areaDensity_split {H : Set (ℂ → ℂ)} {Z A B U : Set ℂ}
    (hA : A ⊆ U) (hB : B ⊆ U) (hdisj : Disjoint A B) (hZ : Z ⊆ A ∪ B)
    (hinj : ∀ h ∈ H, InjOn h U)
    (hmeasB : ∀ h ∈ H, MeasurableSet (h '' B)) :
    areaDensity H Z U ≤
      areaDensity H A U + (1 - areaDensity H A U) * areaDensity H Z B := by
  set α := areaDensity H A U
  set β := areaDensity H Z B
  have hα0 : 0 ≤ α := areaDensity_nonneg H A U
  have hα1 : α ≤ 1 := areaDensity_le_one H A U
  have hβ0 : 0 ≤ β := areaDensity_nonneg H Z B
  have hβ1 : β ≤ 1 := areaDensity_le_one H Z B
  unfold areaDensity
  by_cases hne : ({r : ℝ | ∃ h ∈ H, 0 < volume (h '' U) ∧ volume (h '' U) ≠ ⊤ ∧
      r = areaRatio (h '' (Z ∩ U)) (h '' U)}).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨h, hh, hpos, hfin, rfl⟩
    have hfinA : volume (h '' A) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (image_mono hA))
    have hfinB : volume (h '' B) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (image_mono hB))
    have hdisjImg : Disjoint (h '' A) (h '' B) := by
      rw [Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have hx : x₁ = x₂ := hinj h hh (hA hx₁) (hB hx₂) heq.symm
      exact Set.disjoint_left.mp hdisj hx₁ (hx ▸ hx₂)
    have hABle : volume (h '' A) + volume (h '' B) ≤ volume (h '' U) := by
      rw [← measure_union hdisjImg (hmeasB h hh)]
      exact measure_mono (union_subset (image_mono hA) (image_mono hB))
    have hZsub : h '' (Z ∩ U) ⊆ h '' A ∪ h '' (Z ∩ B) := by
      rintro _ ⟨x, ⟨hxZ, _⟩, rfl⟩
      rcases hZ hxZ with hxA | hxB
      · exact Or.inl ⟨x, hxA, rfl⟩
      · exact Or.inr ⟨x, ⟨hxZ, hxB⟩, rfl⟩
    have hZle : volume (h '' (Z ∩ U)) ≤
        volume (h '' A) + ENNReal.ofReal β * volume (h '' B) := by
      calc volume (h '' (Z ∩ U))
          ≤ volume (h '' A ∪ h '' (Z ∩ B)) := measure_mono hZsub
        _ ≤ volume (h '' A) + volume (h '' (Z ∩ B)) := measure_union_le _ _
        _ ≤ volume (h '' A) + ENNReal.ofReal β * volume (h '' B) := by
            gcongr
            exact measure_image_inter_le_areaDensity hh hfinB
    have htoRealZ : (volume (h '' (Z ∩ U))).toReal ≤
        (volume (h '' A)).toReal + β * (volume (h '' B)).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfinA, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinB⟩) hZle
      rw [ENNReal.toReal_add hfinA (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinB),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ0] at h1
      exact h1
    have htoRealAB : (volume (h '' A)).toReal + (volume (h '' B)).toReal ≤
        (volume (h '' U)).toReal := by
      have h1 := ENNReal.toReal_mono hfin hABle
      rwa [ENNReal.toReal_add hfinA hfinB] at h1
    have hposR : 0 < (volume (h '' U)).toReal := ENNReal.toReal_pos hpos.ne' hfin
    have hAle : (volume (h '' A)).toReal / (volume (h '' U)).toReal ≤ α := by
      have h1 := le_areaDensity (Z := A) hh hpos hfin
      have hinterA : h '' (A ∩ U) ∩ h '' U = h '' A := by
        rw [inter_eq_left.mpr hA, inter_eq_left.mpr (image_mono hA)]
      rwa [areaRatio, hinterA] at h1
    have hinterZ : h '' (Z ∩ U) ∩ h '' U = h '' (Z ∩ U) :=
      inter_eq_left.mpr (image_mono inter_subset_right)
    set a := (volume (h '' A)).toReal / (volume (h '' U)).toReal
    set b := (volume (h '' B)).toReal / (volume (h '' U)).toReal
    have hble : b ≤ 1 - a := by
      have h1 : a + b ≤ 1 := by
        rw [← add_div, div_le_one hposR]
        exact htoRealAB
      linarith
    calc areaRatio (h '' (Z ∩ U)) (h '' U)
        = (volume (h '' (Z ∩ U))).toReal / (volume (h '' U)).toReal := by
          rw [areaRatio, hinterZ]
      _ ≤ ((volume (h '' A)).toReal + β * (volume (h '' B)).toReal) / (volume (h '' U)).toReal := by
          gcongr
      _ = a + β * b := by rw [add_div, mul_div_assoc]
      _ ≤ a + β * (1 - a) := by nlinarith
      _ ≤ α + (1 - α) * β := by nlinarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    nlinarith

/-- Elementary inequality `exp (-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : Real.exp (2 * x) ≥ 1 / (1 - x) := by
    have hpos : 0 < 1 - x := by linarith
    rw [ge_iff_le, div_le_iff₀ hpos]
    have hquad : 1 + 2 * x + (2 * x) ^ 2 / 2 ≤ Real.exp (2 * x) := by
      have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * x) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    nlinarith
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  have hpos : 0 < 1 - x := by linarith
  have hposE : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [inv_le_comm₀ hposE hpos]
  rwa [one_div] at h1

/-- Avila–Moreira Lemma B.5: if `α n₀ < 1`, `α (n+1) ≤ ε (n+1) + (1 - ε (n+1)) * α n`,
and `ε` is summable with `0 ≤ ε n < 1`, then `α` is uniformly bounded strictly below `1`. -/
public theorem uniform_bound_lt_one {α ε : ℕ → ℝ} {n₀ : ℕ}
    (hα₀ : α n₀ < 1)
    (hε0 : ∀ n, 0 ≤ ε n)
    (hε1 : ∀ n, ε n < 1)
    (hrec : ∀ n, n₀ ≤ n → α (n + 1) ≤ ε (n + 1) + (1 - ε (n + 1)) * α n)
    (hsum : Summable ε) :
    ∃ α_max : ℝ, α_max < 1 ∧ ∀ n, n₀ ≤ n → α n ≤ α_max := by
  have htend : Tendsto ε atTop (𝓝 0) := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hN_le : ∀ n ≥ N, ε n ≤ 1 / 2 := fun n hn ↦ by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε0 n)] at this
    exact this.le
  set M := max n₀ N
  have hprod : ∀ k : ℕ, (1 - α n₀) * ∏ i ∈ Finset.range k, (1 - ε (n₀ + 1 + i)) ≤
      1 - α (n₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc]
      have hstep : (1 - ε (n₀ + 1 + k)) * (1 - α (n₀ + k)) ≤ 1 - α (n₀ + (k + 1)) := by
        have hr := hrec (n₀ + k) (Nat.le_add_right n₀ k)
        have heq : n₀ + k + 1 = n₀ + 1 + k := by omega
        have heq2 : n₀ + (k + 1) = n₀ + k + 1 := by omega
        rw [heq2, ← heq]
        nlinarith
      have hnonneg : 0 ≤ 1 - ε (n₀ + 1 + k) := by linarith [hε1 (n₀ + 1 + k)]
      calc (1 - α n₀) * (∏ i ∈ Finset.range k, (1 - ε (n₀ + 1 + i))) * (1 - ε (n₀ + 1 + k))
          = (1 - ε (n₀ + 1 + k)) * ((1 - α n₀) * ∏ i ∈ Finset.range k, (1 - ε (n₀ + 1 + i))) := by
            ring
        _ ≤ (1 - ε (n₀ + 1 + k)) * (1 - α (n₀ + k)) := mul_le_mul_of_nonneg_left ih hnonneg
        _ ≤ 1 - α (n₀ + (k + 1)) := hstep
  set K₀ := M - n₀
  set c₀ := ∏ i ∈ Finset.range K₀, (1 - ε (n₀ + 1 + i))
  have hc₀_pos : 0 < c₀ := Finset.prod_pos fun i _ ↦ by linarith [hε1 (n₀ + 1 + i)]
  set S := ∑' n, ε n
  have hS_nonneg : 0 ≤ S := tsum_nonneg hε0
  set lb := (1 - α n₀) * c₀ * Real.exp (-2 * S)
  have hlb_pos : 0 < lb := by
    have : 0 < 1 - α n₀ := by linarith
    positivity
  refine ⟨1 - lb, by linarith, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hprod_lb : c₀ * Real.exp (-2 * S) ≤ ∏ i ∈ Finset.range k, (1 - ε (n₀ + 1 + i)) := by
    by_cases hk : k ≤ K₀
    · have hsub : Finset.range k ⊆ Finset.range K₀ := Finset.range_mono hk
      have hle1 : c₀ ≤ ∏ i ∈ Finset.range k, (1 - ε (n₀ + 1 + i)) := by
        dsimp only [c₀]
        rw [← Finset.prod_sdiff hsub]
        have hrem : ∏ i ∈ Finset.range K₀ \ Finset.range k, (1 - ε (n₀ + 1 + i)) ≤ 1 := by
          induction (Finset.range K₀ \ Finset.range k) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have h0 : 0 ≤ ∏ i ∈ s, (1 - ε (n₀ + 1 + i)) :=
              Finset.prod_nonneg fun i _ ↦ by linarith [hε1 (n₀ + 1 + i)]
            have ha1 : 1 - ε (n₀ + 1 + a) ≤ 1 := by linarith [hε0 (n₀ + 1 + a)]
            have ha0 : 0 ≤ 1 - ε (n₀ + 1 + a) := by linarith [hε1 (n₀ + 1 + a)]
            nlinarith
        have hpk : 0 ≤ ∏ i ∈ Finset.range k, (1 - ε (n₀ + 1 + i)) :=
          Finset.prod_nonneg fun i _ ↦ by linarith [hε1 (n₀ + 1 + i)]
        nlinarith
      have hexp : Real.exp (-2 * S) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    · have hk' : K₀ < k := Nat.lt_of_not_le hk
      have hsub : Finset.range K₀ ⊆ Finset.range k := Finset.range_mono hk'.le
      rw [← Finset.prod_sdiff hsub]
      have htail : Real.exp (-2 * S) ≤
          ∏ i ∈ Finset.range k \ Finset.range K₀, (1 - ε (n₀ + 1 + i)) := by
        have h1 : Real.exp (-2 * ∑ i ∈ Finset.range k \ Finset.range K₀, ε (n₀ + 1 + i)) ≤
            ∏ i ∈ Finset.range k \ Finset.range K₀, (1 - ε (n₀ + 1 + i)) := by
          rw [Finset.mul_sum, Real.exp_sum]
          have hpoint : ∀ i ∈ Finset.range k \ Finset.range K₀,
              Real.exp (-2 * ε (n₀ + 1 + i)) ≤ 1 - ε (n₀ + 1 + i) := fun i hi ↦ by
            have hiK : K₀ ≤ i := by
              simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
              exact hi.2
            have hiN : N ≤ n₀ + 1 + i := by omega
            exact exp_neg_two_mul_le_one_sub (hε0 _) (hN_le _ hiN)
          gcongr with i hi
          exact hpoint i hi
        have hsum_le : ∑ i ∈ Finset.range k \ Finset.range K₀, ε (n₀ + 1 + i) ≤ S := by
          have hinj : Function.Injective (fun i : ℕ ↦ n₀ + 1 + i) := fun a b h ↦ by dsimp at h; omega
          calc ∑ i ∈ Finset.range k \ Finset.range K₀, ε (n₀ + 1 + i)
              = ∑ m ∈ (Finset.range k \ Finset.range K₀).image (fun i ↦ n₀ + 1 + i), ε m :=
                (Finset.sum_image (fun a _ b _ h ↦ hinj h)).symm
            _ ≤ S := hsum.sum_le_tsum _ (fun m _ ↦ hε0 m)
        exact (Real.exp_le_exp.mpr (by linarith)).trans h1
      calc c₀ * Real.exp (-2 * S)
          ≤ c₀ * ∏ i ∈ Finset.range k \ Finset.range K₀, (1 - ε (n₀ + 1 + i)) :=
            mul_le_mul_of_nonneg_left htail hc₀_pos.le
        _ = (∏ i ∈ Finset.range k \ Finset.range K₀, (1 - ε (n₀ + 1 + i))) * c₀ := mul_comm _ _
  have h1 := hprod k
  have h2 : lb ≤ (1 - α n₀) * ∏ i ∈ Finset.range k, (1 - ε (n₀ + 1 + i)) := by
    rw [show lb = (1 - α n₀) * (c₀ * Real.exp (-2 * S)) by ring]
    exact mul_le_mul_of_nonneg_left hprod_lb (by linarith)
  linarith

/-- Avila–Moreira Remark B.3: if `α (n+1) ≤ ε (n+1) + ε n / (1 - α_max)` and `ε → 0`,
then `α → 0`. -/
public theorem tendsto_zero_of_decay {α ε : ℕ → ℝ} {α_max : ℝ}
    (hα0 : ∀ n, 0 ≤ α n)
    (hrec : ∀ n, α (n + 1) ≤ ε (n + 1) + ε n / (1 - α_max))
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto α atTop (𝓝 0) := by
  have hshift : Tendsto (fun n ↦ α (n + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ hα0 (n + 1)) hrec ?_
    have h1 : Tendsto (fun n ↦ ε (n + 1)) atTop (𝓝 0) :=
      hε.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n ↦ ε n / (1 - α_max)) atTop (𝓝 (0 / (1 - α_max))) :=
      hε.div_const (1 - α_max)
    simpa using h1.add h2
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Countability of a laminar (equal-or-disjoint) family of nonempty open sets in `ℂ`. -/
public lemma countable_laminar_open {S : Set (Set ℂ)}
    (hopen : ∀ U ∈ S, IsOpen U ∧ U.Nonempty)
    (hlam : ∀ U ∈ S, ∀ V ∈ S, U = V ∨ Disjoint U V) :
    S.Countable := by
  have hdisj : S.PairwiseDisjoint id := fun U hU V hV hne ↦
    (hlam U hU V hV).resolve_left hne
  exact hdisj.countable_of_isOpen (fun U hU ↦ (hopen U hU).1) (fun U hU ↦ (hopen U hU).2)

/-- Avila–Moreira Theorem B.1 final step (parameter-partition density elimination):
if `X ⊆ ℂ` has finite planar Lebesgue measure, `α < 1`, and for every open `Y ⊇ X`
there is a laminar family of open parameter pieces `Z x ⊆ Y` covering `X` with
`|X ∩ Z x| ≤ α |Z x|`, then `volume X = 0`. -/
public theorem null_of_laminar_density_lt_one {X : Set ℂ} {α : ℝ}
    (hXfin : volume X ≠ ⊤) (hα : α < 1)
    (hpart : ∀ Y : Set ℂ, IsOpen Y → X ⊆ Y →
      ∃ Z : ℂ → Set ℂ,
        (∀ x ∈ X, x ∈ Z x ∧ Z x ⊆ Y ∧ IsOpen (Z x)) ∧
        (∀ x ∈ X, ∀ y ∈ X, Z x = Z y ∨ Disjoint (Z x) (Z y)) ∧
        (∀ x ∈ X, volume (X ∩ Z x) ≤ ENNReal.ofReal α * volume (Z x))) :
    volume X = 0 := by
  by_contra hne0
  set α' := max α 0
  have hα'0 : 0 ≤ α' := le_max_right _ _
  have hα'1 : α' < 1 := max_lt hα zero_lt_one
  have hαle : ENNReal.ofReal α ≤ ENNReal.ofReal α' := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hposR : 0 < (volume X).toReal := ENNReal.toReal_pos hne0 hXfin
  set ε := (1 - α') * (volume X).toReal / 2
  have hεpos : 0 < ε := by dsimp [ε]; nlinarith
  obtain ⟨Y, hXY, hYopen, hYlt⟩ :=
    X.exists_isOpen_lt_add hXfin (ENNReal.ofReal_pos.mpr hεpos).ne'
  obtain ⟨Z, hZmem, hZlam, hZdens⟩ := hpart Y hYopen hXY
  set S := Z '' X
  have hScount : S.Countable := countable_laminar_open
    (fun U ⟨x, hx, hU⟩ ↦ hU ▸ ⟨(hZmem x hx).2.2, ⟨x, (hZmem x hx).1⟩⟩)
    (fun U ⟨x, hx, hU⟩ V ⟨y, hy, hV⟩ ↦ hU ▸ hV ▸ hZlam x hx y hy)
  have hSdisj : S.PairwiseDisjoint id := fun U ⟨x, hx, hU⟩ V ⟨y, hy, hV⟩ hne ↦
    (hU ▸ hV ▸ hZlam x hx y hy).resolve_left hne
  have : Countable S := hScount.to_subtype
  have hXsub : X ⊆ ⋃ U : S, X ∩ U.1 := fun x hx ↦
    mem_iUnion.mpr ⟨⟨Z x, x, hx, rfl⟩, hx, (hZmem x hx).1⟩
  have hleY : volume X ≤ ENNReal.ofReal α' * volume Y := by
    calc volume X
        ≤ volume (⋃ U : S, X ∩ U.1) := measure_mono hXsub
      _ ≤ ∑' U : S, volume (X ∩ U.1) := measure_iUnion_le _
      _ ≤ ∑' U : S, ENNReal.ofReal α' * volume U.1 := by
          refine ENNReal.tsum_le_tsum fun ⟨U, x, hx, hU⟩ ↦ ?_
          subst hU
          exact (hZdens x hx).trans (by gcongr)
      _ = ENNReal.ofReal α' * ∑' U : S, volume U.1 := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal α' * volume (⋃ U : S, U.1) := by
          rw [measure_iUnion (f := fun U : S ↦ U.1)
            (fun a b hab ↦ hSdisj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
            (fun ⟨U, x, hx, hU⟩ ↦ (hU ▸ (hZmem x hx).2.2).measurableSet)]
      _ ≤ ENNReal.ofReal α' * volume Y := by
          gcongr
          exact iUnion_subset fun ⟨U, x, hx, hU⟩ ↦ hU ▸ (hZmem x hx).2.1
  have hYfin : volume Y ≠ ⊤ :=
    ne_top_of_lt (hYlt.trans_le (ENNReal.add_lt_top.mpr ⟨hXfin.lt_top, ENNReal.ofReal_lt_top⟩).le)
  have h1 : (volume X).toReal ≤ α' * (volume Y).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYfin) hleY
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα'0] at h
  have h2 : (volume Y).toReal ≤ (volume X).toReal + ε := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXfin, ENNReal.ofReal_ne_top⟩) hYlt.le
    rwa [ENNReal.toReal_add hXfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hεpos.le] at h
  have hfactor : α' * (1 + (1 - α') / 2) < 1 := by nlinarith
  have hstrict : α' * ((volume X).toReal + ε) < (volume X).toReal := by
    have heq : α' * ((volume X).toReal + ε) = (α' * (1 + (1 - α') / 2)) * (volume X).toReal := by
      dsimp [ε]; ring
    rw [heq]
    nlinarith
  nlinarith

/-- Avila–Moreira Lemma B.2 (laminar Borel–Cantelli for infinitely many central cascades):
if each `E k` is covered by a laminar family of open subsets of a finite-measure set `Λ₁`
with `|E k ∩ Z k x| ≤ C * r^k * |Z k x|` (`0 ≤ r < 1`), then `volume (limsup E atTop) = 0`. -/
public theorem laminar_borel_cantelli_null {Λ₁ : Set ℂ} {E : ℕ → Set ℂ} {C r : ℝ}
    (hΛ₁ : volume Λ₁ ≠ ⊤) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpart : ∀ k : ℕ, ∃ Z : ℂ → Set ℂ,
      (∀ x ∈ E k, x ∈ Z x ∧ Z x ⊆ Λ₁ ∧ IsOpen (Z x)) ∧
      (∀ x ∈ E k, ∀ y ∈ E k, Z x = Z y ∨ Disjoint (Z x) (Z y)) ∧
      (∀ x ∈ E k, volume (E k ∩ Z x) ≤ ENNReal.ofReal (C * r ^ k) * volume (Z x))) :
    volume (limsup E atTop) = 0 := by
  have hEk : ∀ k : ℕ, volume (E k) ≤ ENNReal.ofReal (C * r ^ k) * volume Λ₁ := by
    intro k
    obtain ⟨Z, hZmem, hZlam, hZdens⟩ := hpart k
    set S := Z '' E k
    have hScount : S.Countable := countable_laminar_open
      (fun U ⟨x, hx, hU⟩ ↦ hU ▸ ⟨(hZmem x hx).2.2, ⟨x, (hZmem x hx).1⟩⟩)
      (fun U ⟨x, hx, hU⟩ V ⟨y, hy, hV⟩ ↦ hU ▸ hV ▸ hZlam x hx y hy)
    have hSdisj : S.PairwiseDisjoint id := fun U ⟨x, hx, hU⟩ V ⟨y, hy, hV⟩ hne ↦
      (hU ▸ hV ▸ hZlam x hx y hy).resolve_left hne
    have : Countable S := hScount.to_subtype
    have hEsub : E k ⊆ ⋃ U : S, E k ∩ U.1 := fun x hx ↦
      mem_iUnion.mpr ⟨⟨Z x, x, hx, rfl⟩, hx, (hZmem x hx).1⟩
    calc volume (E k)
        ≤ volume (⋃ U : S, E k ∩ U.1) := measure_mono hEsub
      _ ≤ ∑' U : S, volume (E k ∩ U.1) := measure_iUnion_le _
      _ ≤ ∑' U : S, ENNReal.ofReal (C * r ^ k) * volume U.1 := by
          refine ENNReal.tsum_le_tsum fun ⟨U, x, hx, hU⟩ ↦ ?_
          subst hU
          exact hZdens x hx
      _ = ENNReal.ofReal (C * r ^ k) * ∑' U : S, volume U.1 := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (C * r ^ k) * volume (⋃ U : S, U.1) := by
          rw [measure_iUnion (f := fun U : S ↦ U.1)
            (fun a b hab ↦ hSdisj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
            (fun ⟨U, x, hx, hU⟩ ↦ (hU ▸ (hZmem x hx).2.2).measurableSet)]
      _ ≤ ENNReal.ofReal (C * r ^ k) * volume Λ₁ := by
          gcongr
          exact iUnion_subset fun ⟨U, x, hx, hU⟩ ↦ hU ▸ (hZmem x hx).2.1
  apply measure_limsup_atTop_eq_zero
  have hsum_real : Summable (fun k : ℕ ↦ C * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hsum_enn : (∑' k : ℕ, ENNReal.ofReal (C * r ^ k)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC (pow_nonneg hr0 k)) hsum_real]
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum_enn hΛ₁) ?_
  calc ∑' k : ℕ, volume (E k)
      ≤ ∑' k : ℕ, ENNReal.ofReal (C * r ^ k) * volume Λ₁ := ENNReal.tsum_le_tsum hEk
    _ = (∑' k : ℕ, ENNReal.ofReal (C * r ^ k)) * volume Λ₁ := ENNReal.tsum_mul_right

end
end MandelbrotArea.Periods.Parapuzzle
