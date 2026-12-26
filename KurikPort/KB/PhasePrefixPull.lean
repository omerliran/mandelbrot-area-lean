module

public import KB.Phases
public import KB.PhasePrefixDiameter
public import MLC.TnOD
public import MLC.ArmLoop

/-!
# A fixed hybrid prefix, with physical phases

The shifted partition lives in the filled set at its own parameter.
Its inverse images under the fixed conjugacy are advanced in the
original plane. The forward inclusions alone would not identify these
advances, so we first establish exact return images.
-/

@[expose] public section
noncomputable section

open Set Function Metric MLC
open scoped Classical

namespace MandelbrotArea.Kurik.Rate.Prefix

variable {c d : ℂ} {P : ℕ}

section Tail

variable (F : Phases d)

lemma tail_sub {n m : ℕ} (h : n ≤ m) (i : ℕ) : F.X m i ⊆ F.X n i := by
  induction m, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih => exact (F.sub m i).trans ih

lemma tail_iter (n i k : ℕ) : (f d)^[k] '' F.X n i = F.X n (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [image_iterate_eq, iterate_succ_apply', ← image_iterate_eq, ih, F.image, ← Nat.add_assoc]

lemma tail_fill (n i : ℕ) : F.X n i ⊆ Prim.fill d := by
  intro z hz
  have hub : ∀ k, (f d)^[k] z ∈ F.X 0 0 := by
    intro k
    rw [F.congr 0 0 (i+k) (by simp only [F.start, Nat.mod_one]), ← tail_iter F]
    exact mem_image_of_mem _ (tail_sub F (Nat.zero_le n) i hz)
  exact (F.compact 0 0).isBounded.subset (range_subset_iff.mpr hub)

lemma tail_small {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℕ, ∀ l ≥ h, ∀ n i, diam (F.X (n+l) i) ≤ ε * diam (F.X n i) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨F.h * k, fun l hl n i => ?_⟩
  have H : ∀ m, diam (F.X (n + F.h * m) i) ≤ (1/2 : ℝ)^m * diam (F.X n i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ', mul_assoc]
      exact (F.decay _ le_rfl _ _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  exact (diam_mono (tail_sub F (Nat.add_le_add_left hl n) i)
    (F.compact _ _).isBounded).trans ((H k).trans (mul_le_mul_of_nonneg_right hk.le diam_nonneg))

lemma tail_free {n i : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ F.X n i) (he : f d z = z) : False := by
  have h1 : 1 < F.p n := by
    rw [← F.start]
    exact strictMono_nat_of_lt_succ F.lt hn
  have h2 : i % F.p n ≠ (i+1) % F.p n := by
    intro h
    have h₀ : 1 ≡ 0 [MOD F.p n] := Nat.ModEq.add_left_cancel' i h.symm
    exact h1.not_ge (Nat.le_of_dvd one_pos (Nat.modEq_zero_iff_dvd.mp h₀))
  have h3 : z ∈ F.X n (i+1) := by
    rw [← F.image]
    exact ⟨z,hz,he⟩
  have h4 := F.sep n i (i+1) h2 z hz z h3
  rw [sub_self, norm_zero] at h4
  exact (mul_pos F.pos ((F.size n i).trans_le (le_max_left _ _))).not_ge h4

end Tail

/-- All data used in the fixed-prefix argument. No condition on the
earlier types of the renormalizations enters here. -/
structure Lift (c d : ℂ) (P : ℕ) where
  U : Set ℂ
  V : Set ℂ
  N : Set ℂ
  ψ : ℂ → ℂ
  β : ℂ
  hp : 1 < P
  D : Tn.HDat c P d U V N ψ β
  F : Phases d

namespace Lift

variable (L : Lift c d P)

abbrev core := HC.Kf (f c)^[P] L.U

include L in
lemma pos : 0 < P := Nat.zero_lt_one.trans L.hp

lemma compact_core : IsCompact L.core := LitRen.K_compact Tn.hyps.riem L.pos L.D.dat.ql

include L in
lemma mem_M : c ∈ M := LitRen.mem_M_of L.pos L.D.dat.ql L.D.dat.zero

def pull (n i : ℕ) := L.core ∩ L.ψ ⁻¹' L.F.X n i

lemma pull_image (n i : ℕ) : L.ψ '' L.pull n i = L.F.X n i := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  · intro w hw
    have h := tail_fill L.F n i hw
    rw [← L.D.dat.img] at h
    obtain ⟨z,hz,rfl⟩ := h
    exact ⟨z,⟨hz,hw⟩,rfl⟩

lemma pull_geom (n i : ℕ) : IsCompact (L.pull n i) ∧ IsConnected (L.pull n i) := by
  obtain ⟨s,hs,he⟩ := ArmLoop.inv_cont L.compact_core
    (L.D.dat.cont.mono L.D.dat.sub) (L.D.dat.inj.mono L.D.dat.sub)
  have hsub : L.F.X n i ⊆ L.ψ '' L.core := by
    rw [L.D.dat.img]
    exact tail_fill L.F n i
  have eq : s '' L.F.X n i = L.pull n i := by
    rw [← L.pull_image, image_image]
    exact (image_congr (g := id) fun z (hz : z ∈ L.pull n i) => he z hz.1).trans (image_id _)
  rw [← eq]
  exact ⟨(L.F.compact n i).image_of_continuousOn (hs.mono hsub),
    (L.F.conn n i).image _ (hs.mono hsub)⟩

lemma pull_succ (n i : ℕ) : (f c)^[P] '' L.pull n i = L.pull n (i+1) := by
  have a := L.D.dat
  have step : ∀ z ∈ L.core, L.ψ ((f c)^[P] z) = f d (L.ψ z) :=
    fun z hz => a.conj z (a.sub hz) (a.sub (HC.Kf_maps hz))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨HC.Kf_maps hz.1, ?_⟩
    rw [mem_preimage, step _ hz.1, ← L.F.image]
    exact mem_image_of_mem _ hz.2
  · rintro w ⟨hw,hw'⟩
    rw [mem_preimage, ← L.F.image, ← L.pull_image n i] at hw'
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hw'
    exact ⟨z,hz,a.inj (a.sub (HC.Kf_maps hz.1)) (a.sub hw) ((step _ hz.1).trans he)⟩

/-- The physical piece at time `i` and shifted level `n`. -/
def part (n i : ℕ) := (f c)^[i] '' L.pull n 0

lemma part_add (n i k : ℕ) : (f c)^[k] '' L.part n i = L.part n (k+i) := by
  rw [part, part, image_image]
  simp only [iterate_add_apply]

lemma part_mul (n i : ℕ) : L.part n (P * i) = L.pull n i := by
  induction i with
  | zero => simp [part]
  | succ i ih =>
    rw [Nat.mul_succ, Nat.add_comm, ← L.part_add, ih, L.pull_succ]

lemma part_repr (n i : ℕ) :
    L.part n i = (f c)^[i % P] '' L.pull n (i / P) := by
  rw [← L.part_mul, L.part_add, Nat.mod_add_div]

lemma part_mem (n i : ℕ) : x c i ∈ L.part n i := by
  have hz : (0 : ℂ) ∈ L.pull n 0 := by
    refine ⟨L.D.dat.zero, ?_⟩
    rw [mem_preimage, Tn.dat_zero L.pos L.D.dat]
    exact L.F.mem n 0
  exact mem_image_of_mem _ hz

lemma part_compact (n i : ℕ) : IsCompact (L.part n i) :=
  (L.pull_geom n 0).1.image (Pseudo.f_iter_diff c i).continuous

lemma part_connected (n i : ℕ) : IsConnected (L.part n i) :=
  (L.pull_geom n 0).2.image _ (Pseudo.f_iter_diff c i).continuous.continuousOn

lemma part_image (n i : ℕ) : f c '' L.part n i = L.part n (i+1) := by
  simpa only [iterate_one, Nat.add_comm] using L.part_add n i 1

lemma part_fill (n i : ℕ) : L.part n i ⊆ Prim.fill c := by
  rintro _ ⟨z,hz,rfl⟩
  exact Prim.fill_iter (LitRen.K_fill L.pos L.D.dat.ql hz.1) i

lemma part_sub {n m : ℕ} (h : n ≤ m) (i : ℕ) : L.part m i ⊆ L.part n i :=
  image_mono (fun _ hz => ⟨hz.1, tail_sub L.F h 0 hz.2⟩)

lemma part_congr (n i j : ℕ) (h : i % (P * L.F.p n) = j % (P * L.F.p n)) :
    L.part n i = L.part n j := by
  have hr : i % P = j % P := Nat.ModEq.of_dvd (dvd_mul_right _ _) h
  have hq : i / P % L.F.p n = j / P % L.F.p n := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]
  rw [L.part_repr n i, L.part_repr n j, hr, pull, pull, L.F.congr _ _ _ hq]

end Lift
end MandelbrotArea.Kurik.Rate.Prefix
