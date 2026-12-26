module

public import KB.PhasePrefixChart

/-!
# Uniform bounds for all translates

For a fixed prefix there are only finitely many charts. Two pieces in
the same chart inherit their separation from the shifted partition.
Pieces in different charts already lie in disjoint compacta from the
first nontrivial shifted level.
-/

public section
noncomputable section

open Set Function Metric MLC
open scoped Classical

namespace MandelbrotArea.Kurik.Rate.Prefix.Lift

variable {c d : ℂ} {P : ℕ} (L : Lift c d P)

lemma push_uniform (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ r < P, Bound (L.frame r) id (L.chart r) C A := by
  obtain ⟨A, ha, h⟩ := finite_bound (ι := Fin P)
    (R := fun r A => Bound (L.frame r) id (L.chart r) C A)
    (fun r => (L.chart_compare r r.isLt).push _ hC) (fun _ _ _ h h' => h'.mono h)
  exact ⟨A, ha, fun r hr => h ⟨r,hr⟩⟩

lemma pull_uniform (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ r < P, Bound (L.frame r) (L.chart r) id C A := by
  obtain ⟨A, ha, h⟩ := finite_bound (ι := Fin P)
    (R := fun r A => Bound (L.frame r) (L.chart r) id C A)
    (fun r => (L.chart_compare r r.isLt).pull _ hC) (fun _ _ _ h h' => h'.mono h)
  exact ⟨A, ha, fun r hr => h ⟨r,hr⟩⟩

include L in
lemma root_size : 0 < diam (Prim.fill c) :=
  (L.part_size 1 0).trans_le (diam_mono (L.part_fill 1 0) (Tn.fill_compact L.mem_M).isBounded)

lemma root_step : ∃ A : ℝ, 0 < A ∧ ∀ i, diam (Prim.fill c) ≤ A * diam (L.part 1 i) := by
  let m := P * L.F.p 1
  have hm : 0 < m := Nat.mul_pos L.pos (lt_trans (by rw [L.F.start]; decide) (L.F.lt 0))
  obtain ⟨A, ha, h⟩ := finite_bound (ι := Fin m)
    (R := fun i A => diam (Prim.fill c) ≤ A * diam (L.part 1 i))
    (fun i => ⟨_, div_pos L.root_size (L.part_size 1 i),
      le_of_eq (div_mul_cancel₀ _ (L.part_size 1 i).ne').symm⟩)
    (fun _ _ _ h h' => h'.trans (mul_le_mul_of_nonneg_right h diam_nonneg))
  refine ⟨A, ha, fun i => ?_⟩
  have hh := h ⟨i % m, Nat.mod_lt _ hm⟩
  rw [L.part_congr 1 (i%m) i (Nat.mod_mod i m)] at hh
  exact hh

lemma translated_step :
    ∃ A : ℝ, 0 < A ∧ ∀ n i, diam (L.part n i) ≤ A * diam (L.part (n+1) i) := by
  have ha : 0 < L.F.A := lt_of_lt_of_le one_pos L.F.one
  obtain ⟨D, hd, h⟩ := L.pull_uniform (2 * L.F.A) (by positivity)
  refine ⟨2 * D, by positivity, fun n i => ?_⟩
  have hr := Nat.mod_lt i L.pos
  have hstep := L.F.step n (address P i)
  rw [← L.chart_image, ← L.chart_image] at hstep
  have hi := (h _ hr).diameters ha.le hd.le (L.frame_compact _) (L.chart_cont _ hr)
    continuousOn_id (L.part_frame n i) (L.part_sub (Nat.le_succ n) i) (L.part_compact _ _)
    ⟨_,L.part_mem _ _⟩ hstep
  simpa only [image_id] using hi

lemma translated_decay : ∃ h : ℕ, ∀ l ≥ h, ∀ n i,
    diam (L.part (n+l) i) ≤ (1/2 : ℝ) * diam (L.part n i) := by
  obtain ⟨D, hd, h⟩ := L.push_uniform (2 * 2) (by norm_num)
  obtain ⟨k,hk⟩ := tail_small L.F (ε := 1 / (4 * D)) (by positivity)
  refine ⟨k, fun l hl n i => ?_⟩
  by_contra! hbig
  have hr := Nat.mod_lt i L.pos
  have hsize : diam (id '' L.part n i) ≤ 2 * diam (id '' L.part (n+l) i) := by
    rw [image_id, image_id]; linarith
  have hi := (h _ hr).diameters (by norm_num) hd.le (L.frame_compact _) continuousOn_id
    (L.chart_cont _ hr) (L.part_frame n i) (L.part_sub (Nat.le_add_right n l) i)
    (L.part_compact _ _) ⟨_, L.part_mem _ _⟩ hsize
  rw [L.chart_image, L.chart_image] at hi
  have he := hk l hl n (address P i)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at he
  nlinarith [L.F.size n (address P i)]

lemma same_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ n i j, i % P = j % P → i % (P * L.F.p n) ≠ j % (P * L.F.p n) →
      ∀ z ∈ L.part n i, ∀ w ∈ L.part n j, diam (L.part n i) ≤ A * ‖z - w‖ := by
  obtain ⟨D, hd, h⟩ := L.pull_uniform L.F.δ⁻¹ (inv_pos.mpr L.F.pos)
  refine ⟨2 * D, by positivity, fun n i j hr hne z hz w hw => ?_⟩
  have hz' : L.chart (i%P) z ∈ L.F.X n (address P i) := by
    rw [← L.chart_image]; exact mem_image_of_mem _ hz
  have hw' : L.chart (i%P) w ∈ L.F.X n (address P j) := by
    rw [← L.chart_image n j, hr]; exact mem_image_of_mem _ hw
  have hwS : w ∈ L.frame (i%P) := by rw [hr]; exact L.part_frame n j hw
  have hsep := L.F.sep n _ _ (address_ne hr hne) _ hz' _ hw'
  have h₁ : diam (L.chart (i%P) '' L.part n i) ≤
      L.F.δ⁻¹ * ‖L.chart (i%P) w - L.chart (i%P) z‖ := by
    rw [L.chart_image, le_inv_mul_iff₀ L.F.pos, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) L.F.pos.le).trans hsep
  have hb := ((L.part_compact n i).image_of_continuousOn
    ((L.chart_cont _ (Nat.mod_lt i L.pos)).mono (L.part_frame n i))).isBounded
  have hh := (h _ (Nat.mod_lt i L.pos)).diam_point (L.part_frame n i) hb hz hwS h₁
  rwa [image_id, id_eq, id_eq, norm_sub_rev] at hh

lemma distinct_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ i j, i % P ≠ j % P →
      ∀ z ∈ L.part 1 i, ∀ w ∈ L.part 1 j, diam (Prim.fill c) ≤ A * ‖z - w‖ := by
  let m := P * L.F.p 1
  have hm : 0 < m := Nat.mul_pos L.pos (lt_trans (by rw [L.F.start]; decide) (L.F.lt 0))
  let R (e : Fin m × Fin m) (A : ℝ) :=
    e.1.val % P ≠ e.2.val % P → ∀ z ∈ L.part 1 e.1, ∀ w ∈ L.part 1 e.2,
      diam (Prim.fill c) ≤ A * ‖z - w‖
  have hR : ∀ e, ∃ A, 0 < A ∧ R e A := by
    rintro ⟨i,j⟩
    by_cases h : i.val % P = j.val % P
    · exact ⟨1,one_pos, fun hne => (hne h).elim⟩
    obtain ⟨A,ha,H⟩ := compact_bound (L.part_compact 1 i) (L.part_compact 1 j)
      ⟨_,L.part_mem _ _⟩ ⟨_,L.part_mem _ _⟩ (L.disjoint_residues one_pos h) _ L.root_size
    exact ⟨A,ha,fun _ => H⟩
  obtain ⟨A,ha,H⟩ := finite_bound hR (fun _ _ _ h h' hne z hz w hw =>
    (h' hne z hz w hw).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  refine ⟨A, ha, fun i j hne => ?_⟩
  have hmod : (i % m) % P ≠ (j % m) % P := by
    have hd : P ∣ m := dvd_mul_right _ _
    rwa [Nat.mod_mod_of_dvd i hd, Nat.mod_mod_of_dvd j hd]
  have h := H (⟨i%m,Nat.mod_lt _ hm⟩, ⟨j%m,Nat.mod_lt _ hm⟩) hmod
  change ∀ z ∈ L.part 1 (i%m), ∀ w ∈ L.part 1 (j%m), _ at h
  rwa [L.part_congr 1 (i%m) i (Nat.mod_mod i m), L.part_congr 1 (j%m) j (Nat.mod_mod j m)] at h

lemma translated_sep :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ≥ 1, ∀ i j, i % (P * L.F.p n) ≠ j % (P * L.F.p n) →
      ∀ z ∈ L.part n i, ∀ w ∈ L.part n j,
      δ * max (diam (L.part n i)) (diam (L.part n j)) ≤ ‖z - w‖ := by
  obtain ⟨A,ha,H⟩ := L.same_bound
  obtain ⟨B,_,G⟩ := L.distinct_bound
  have hp := ha.trans_le (le_max_left A B)
  have hh : ∀ n ≥ 1, ∀ i j, i % (P * L.F.p n) ≠ j % (P * L.F.p n) →
      ∀ z ∈ L.part n i, ∀ w ∈ L.part n j, diam (L.part n i) ≤ max A B * ‖z - w‖ := by
    intro n hn i j h z hz w hw
    rcases eq_or_ne (i % P) (j % P) with he | he
    · exact (H n i j he h z hz w hw).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hi := G i j he _ (L.part_sub hn i hz) _ (L.part_sub hn j hw)
    exact (diam_mono (L.part_fill n i) (Tn.fill_compact L.mem_M).isBounded).trans
      (hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  refine ⟨(max A B)⁻¹, inv_pos.mpr hp, fun n hn i j h z hz w hw => ?_⟩
  rw [inv_mul_le_iff₀ hp]
  exact max_le (hh n hn i j h z hz w hw) (by rw [norm_sub_rev]; exact hh n hn j i h.symm w hw z hz)

end MandelbrotArea.Kurik.Rate.Prefix.Lift
