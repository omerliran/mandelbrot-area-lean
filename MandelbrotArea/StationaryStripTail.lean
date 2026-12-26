module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith

/-!
# Decay of the mass of a disk on the ends of a periodic strip

The supremum over compact subsets of a column is approximated by one
compact set. Any disk sufficiently far up or down the column can be
adjoined to this set, so its mass is small. Two half-open ranges for
the center cover one period and keep the disk inside a unit column.
-/

open Set MeasureTheory Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {D : ℂ → ℝ} {R B ε : ℝ}

/-- A compact subset far from the real axis can be adjoined to an
almost maximizing compact set without overlap. -/
private lemma outside {U : Set ℂ} (ct : ContinuousOn D U)
    (bound : ∀ K : Set ℂ, IsCompact K → K ⊆ U → (∫ z in K, D z) ≤ B)
    (ep : 0 < ε) :
    ∃ H : ℝ, ∀ L : Set ℂ, IsCompact L → L ⊆ U → (∀ z ∈ L, H < |z.im|) →
      (∫ z in L, D z) ≤ ε := by
  let A := {t : ℝ | ∃ K : Set ℂ, IsCompact K ∧ K ⊆ U ∧ (∫ z in K, D z) = t}
  have ne : A.Nonempty := ⟨_, ∅, isCompact_empty, empty_subset _, rfl⟩
  have bd : BddAbove A := by
    refine ⟨B, ?_⟩
    rintro _ ⟨K, k, sub, rfl⟩
    exact bound K k sub
  obtain ⟨_, ⟨K, k, sub, rfl⟩, near⟩ :=
    exists_lt_of_lt_csSup ne (sub_lt_self (sSup A) ep)
  obtain ⟨H, small⟩ := k.isBounded.exists_norm_le
  refine ⟨H, fun L l inc far ↦ ?_⟩
  have d : Disjoint K L := disjoint_left.mpr fun {z} hz h ↦
    (far z h).not_ge ((Complex.abs_im_le_norm z).trans (small z hz))
  have upper : (∫ z in K ∪ L, D z) ≤ sSup A :=
    le_csSup bd ⟨_, k.union l, union_subset sub inc, rfl⟩
  rw [setIntegral_union d l.measurableSet ((ct.mono sub).integrableOn_compact k)
    ((ct.mono inc).integrableOn_compact l)] at upper
  linarith only [near, upper]

private lemma disk_height {x z : ℂ} (h : z ∈ closedBall x (1/4)) :
    |x.im| - |z.im| ≤ 1/4 := by
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (by
    rw [← dist_eq_norm, dist_comm]
    exact mem_closedBall.mp h)

/-- Translate a disk by an integer, using periodicity only on the disk. -/
private lemma shift_disk (per : ∀ z : ℂ, R < |z.im| → D (z + 1) = D z)
    (x : ℂ) (h : R + 1/4 < |x.im|) (n : ℤ) :
    (∫ z in closedBall x (1/4), D z) = ∫ z in closedBall (x - n) (1/4), D z := by
  have pre : (fun z : ℂ ↦ z - n) ⁻¹' closedBall (x - n) (1/4) = closedBall x (1/4) :=
    (IsometryEquiv.subRight (n : ℂ)).isometry.preimage_closedBall x _
  rw [← (measurePreserving_sub_right volume (n : ℂ)).setIntegral_preimage_emb
    (MeasurableEquiv.subRight _).measurableEmbedding D (closedBall (x - n) (1/4)), pre]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  have rz : R < |z.im| := by linarith only [h, disk_height hz]
  have p : Function.Periodic (fun t : ℝ ↦ D (z + t)) 1 := by
    intro t
    simp only [Complex.ofReal_add, Complex.ofReal_one, ← add_assoc]
    exact per _ (by simpa using rz)
  simpa [sub_eq_add_neg] using (p.int_mul_eq (-n)).symm

/-- Uniform upper decay of the mass on disks of radius one quarter,
assuming an upper bound on compact subsets in each unit column. -/
public theorem strip_tail (ct : ContinuousOn D {z : ℂ | R < |z.im|})
    (per : ∀ z : ℂ, R < |z.im| → D (z + 1) = D z)
    (mass : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | R < |z.im|} →
      (∀ x ∈ K, ∀ y ∈ K, |x.re - y.re| < 1) → (∫ z in K, D z) ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ x : ℂ, M < |x.im| →
      (∫ z in closedBall x (1/4), D z) ≤ ε := by
  intro ε ep
  have column (a : ℝ) : ∃ M : ℝ, ∀ x : ℂ, a ≤ x.re → x.re < a + 1/2 → M < |x.im| →
      (∫ z in closedBall x (1/4), D z) ≤ ε := by
    let U := {z : ℂ | R < |z.im| ∧ a - 1/4 ≤ z.re ∧ z.re < a + 3/4}
    have sub : U ⊆ {z : ℂ | R < |z.im|} := fun _ hz ↦ hz.1
    have bound : ∀ K : Set ℂ, IsCompact K → K ⊆ U → (∫ z in K, D z) ≤ B := by
      refine fun K k inc ↦ mass K k (inc.trans sub) fun x hx y hy ↦ ?_
      obtain ⟨xl, xu⟩ := (inc hx).2
      obtain ⟨yl, yu⟩ := (inc hy).2
      exact abs_lt.mpr ⟨by linarith only [xl, yu], by linarith only [yl, xu]⟩
    obtain ⟨H, far⟩ := outside (ct.mono sub) bound ep
    refine ⟨max R H + 1/4, fun x xl xu hi ↦ far _ (isCompact_closedBall _ _) ?_ ?_⟩
    · intro z hz
      have v := mem_closedBall.mp hz
      rw [dist_eq_norm] at v
      have u := (Complex.abs_re_le_norm _).trans v
      rw [Complex.sub_re, abs_le] at u
      exact ⟨by linarith only [hi, disk_height hz, le_max_left R H],
        by linarith only [xl, u.1], by linarith only [xu, u.2]⟩
    · exact fun z hz ↦ by linarith only [hi, disk_height hz, le_max_right R H]
  obtain ⟨L, left⟩ := column 0
  obtain ⟨T, right⟩ := column (1/2)
  refine ⟨max (R + 1/4) (max L T), fun x hx ↦ ?_⟩
  obtain ⟨h, m⟩ := max_lt_iff.mp hx
  let y := x - (⌊x.re⌋ : ℂ)
  rw [shift_disk per x h ⌊x.re⌋]
  have im : y.im = x.im := by simp [y]
  have re : y.re = x.re - ⌊x.re⌋ := by simp [y]
  rw [← im, max_lt_iff] at m
  rcases lt_or_ge y.re (1/2) with v | v
  · exact left y (re ▸ sub_nonneg.mpr (Int.floor_le _)) (by simpa using v) m.1
  · exact right y v (by linarith only [re, Int.lt_floor_add_one x.re]) m.2

end
end MandelbrotArea.Periods.Stationary
