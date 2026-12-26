module

public import KB.RatePullback

/-!
# Detecting loss at a deep critical fold

A fixed disk sees both inverse branches. Their pulled-back coefficients
are normalized by the same complex factor. Vanishing local defect then
forces equality in the triangle inequality throughout that disk, which
is impossible since exactly one limiting coefficient has a pole at zero.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open MLC.Quad (pull)
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} {P : Phases c}

namespace Landing

variable {H : P.Landing} {B : Set ℂ} (D : H.Profile)
    (X : Sheet B P.clearance (fun i => (D.F i).X) D.X)
    (Y : Sheet B P.clearance (fun i => (D.F i).Y) D.Y)

theorem Profile.loss_bound {i : ℕ} (hX : MapsTo (D.C.input X i) B (ball 0 D.C.r))
    (hY : MapsTo (D.C.input Y i) B (ball 0 D.C.r)) :
    let L := fun z => triangleLoss (D.C.scaled X i z) (D.C.scaled Y i z)
    IntegrableOn L B ∧
      (∫ z in B, L z) ≤ 2 * ((H.S.test (D.C.φ i)).error D.C.K / D.C.θ i ^ 2) := by
  let T := H.S.test (D.C.φ i)
  obtain ⟨dx, ix, hx⟩ := D.C.branch_data X hX
  obtain ⟨dy, iy, hy⟩ := D.C.branch_data Y hY
  have hd : (T.d : ℂ) ≠ 0 := by exact_mod_cast T.positive.ne'
  have he : ∀ z ∈ B, (MLC.f c)^[D.C.length i] (T.z + (T.d : ℂ) * D.C.branch X i z) =
      (MLC.f c)^[D.C.length i] (T.z + (T.d : ℂ) * D.C.branch Y i z) := by
    intro z hz
    simpa only [observerMap, Complex.real_smul, Test.d, T] using D.common_target X Y hX hY hz
  have h := T.defect.integral_loss_le_affine T.witness.measurable_of_poles
    (t := D.C.length i) (D.C.time i) T.z hd (norm_pos_iff.mp T.pos_value)
    X.openB dx dy ix iy hx hy he
  let L := fun z => triangleLoss (pull (D.C.branch X i) T.coeff z) (pull (D.C.branch Y i) T.coeff z)
  have hq : T.coeff = fun w => T.Q (T.z + (T.d : ℂ) * w) / T.Q T.z := by
    funext w
    simp only [Test.coeff, observerMap, Complex.real_smul, Test.d]
  have hL : IntegrableOn L B ∧ (∫ z in B, L z) ≤ 2 * T.error D.C.K := by
    simpa only [hq, Test.error, observerMap, Complex.real_smul, Test.d, L] using h
  simp only [Cut.scaled, triangleLoss_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (D.C.scale i).le]
  refine ⟨hL.1.div_const _, ?_⟩
  rw [integral_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hL.2 (sq_nonneg _)

theorem continuous_coeffLimit (H : P.Landing) {U : ℕ → ℂ → ℂ} {V : ℂ → ℂ}
    (S : Sheet B P.clearance U V) : ContinuousOn (H.coeffLimit V) B :=
  (continuousOn_const.mul (((S.hol.deriv isOpen_ball).continuousOn.mono S.sub).pow 2)).div
    (S.hol.continuousOn.mono S.sub) S.nz

include D X Y in
theorem Profile.contradiction (hne : B.Nonempty) : False := by
  let L := fun i z => triangleLoss (D.C.scaled X i z) (D.C.scaled Y i z)
  let F := fun z => triangleLoss (H.coeffLimit D.X z) (H.coeffLimit D.Y z)
  let E := fun i => 2 * ((H.S.test (D.C.φ i)).error D.C.K / D.C.θ i ^ 2)
  have hx := H.continuous_coeffLimit X
  have hy := H.continuous_coeffLimit Y
  have hF : ContinuousOn F B := (hx.norm.add hy.norm).sub (hx.add hy).norm
  have hE : Tendsto E atTop (𝓝 0) := by simpa only [mul_zero] using D.C.loss.const_mul 2
  apply D.incompatible hne X Y
  apply eq_zero_of_small_loss (L := L) X.openB hF (fun _ _ => triangleLoss_nonneg _ _) _ hE
  · filter_upwards [D.C.eventually_input X D.C.pos, D.C.eventually_input Y D.C.pos] with i hi hj
    obtain ⟨hi', hb⟩ := D.loss_bound X Y hi hj
    exact ⟨hi', fun _ _ => triangleLoss_nonneg _ _, hb⟩
  · intro z hz
    have tx := D.C.scaled_tendsto X hz
    have ty := D.C.scaled_tendsto Y hz
    exact (tx.norm.add ty.norm).sub (tx.add ty).norm

theorem impossible (H : P.Landing) : False := by
  obtain ⟨D⟩ := profile H
  obtain ⟨B, hne, ⟨X⟩, ⟨Y⟩⟩ := D.sheets
  exact D.contradiction X Y hne

end Landing

theorem hasRecords (P : Phases c) : P.HasRecords := by
  by_contra hn
  obtain ⟨H⟩ := landing_of_no_records hn
  exact H.impossible

end MandelbrotArea.Kurik.Rate.Phases
