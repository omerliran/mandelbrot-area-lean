module

public import KB.PhasePrefixPull

/-!
# Comparing the translated pieces in one fixed coordinate system

The map from a nonzero residue to the next return is univalent on an
open neighborhood of that residue. This uses the two possible preimages
in a quadratic-like restriction. We never invert the critical step.
-/

@[expose] public section
noncomputable section

open Set Function Metric MLC
open scoped Classical

namespace MandelbrotArea.Kurik.Rate.Prefix

def finish (P r : ℕ) : ℕ := if r = 0 then 0 else P - r

def address (P i : ℕ) : ℕ := i / P + if i % P = 0 then 0 else 1

lemma add_finish {P : ℕ} (hp : 0 < P) (i : ℕ) :
    finish P (i % P) + i = P * address P i := by
  have hi := Nat.mod_lt i hp
  have hd := Nat.div_add_mod i P
  unfold finish address
  split_ifs
  · rw [Nat.add_zero]
    omega
  · rw [Nat.mul_succ]
    omega

lemma address_ne {P i j p : ℕ} (hr : i % P = j % P)
    (h : i % (P*p) ≠ j % (P*p)) : address P i % p ≠ address P j % p := by
  intro he
  unfold address at he
  rw [hr] at he
  have hd : i / P ≡ j / P [MOD p] :=
    Nat.ModEq.add_right_cancel' (if j % P = 0 then 0 else 1) he
  have hmul := (hd.mul_left' P).add_left (j % P)
  have hi := Nat.mod_add_div i P
  rw [hr] at hi
  rw [hi, Nat.mod_add_div] at hmul
  exact h hmul

namespace Lift

variable {c d : ℂ} {P : ℕ} (L : Lift c d P)

/-- The compact translate at residue `r`. -/
def frame (r : ℕ) := (f c)^[r] '' L.core

/-- The remaining regular steps followed by the hybrid conjugacy. -/
def chart (r : ℕ) : ℂ → ℂ := L.ψ ∘ (f c)^[finish P r]

lemma part_frame (n i : ℕ) : L.part n i ⊆ L.frame (i % P) := by
  rw [L.part_repr]
  exact image_mono inter_subset_left

lemma frame_compact (r : ℕ) : IsCompact (L.frame r) :=
  L.compact_core.image (Pseudo.f_iter_diff c r).continuous

lemma finish_maps (r : ℕ) (hr : r < P) :
    MapsTo (f c)^[finish P r] (L.frame r) L.core := by
  by_cases h0 : r = 0
  · subst r
    simpa [frame, finish] using (mapsTo_id L.core)
  · rw [finish, ite_eq_right h0]
    rintro _ ⟨z,hz,rfl⟩
    rw [LitRen.split_iter hr.le]
    exact HC.Kf_maps hz

lemma finish_inj (r : ℕ) (hr : r < P) :
    InjOn (f c)^[finish P r] ((f c)^[r] '' L.U) := by
  by_cases h0 : r = 0
  · rw [finish, ite_eq_left h0, iterate_zero]
    exact injOn_id _
  · rw [finish, ite_eq_right h0]
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    rw [LitRen.split_iter hr.le, LitRen.split_iter hr.le] at he
    rcases LitRen.top_pm L.pos L.D.dat.ql hz hw he with rfl | rfl
    · rfl
    · exact (Pseudo.f_iter_even c z (Nat.pos_of_ne_zero h0)).symm

lemma chart_cont (r : ℕ) (hr : r < P) : ContinuousOn (L.chart r) (L.frame r) :=
  L.D.dat.cont.comp (Pseudo.f_iter_diff c _).continuous.continuousOn
    (fun _ hz => L.D.dat.sub (L.finish_maps r hr hz))

lemma chart_compare (r : ℕ) (hr : r < P) : Compare (L.frame r) (L.chart r) := by
  obtain ⟨H, Q⟩ := L.D.mqc
  have hybrid := compare_hybrid Q L.D.pos L.compact_core L.D.dat.sub
  have hreg := compare_hol ((Pseudo.isOpenMap_iter c r) _ L.D.dat.ql.1)
    (Pseudo.f_iter_diff c _).differentiableOn (L.finish_inj r hr)
    (L.frame_compact r) (image_mono (show L.core ⊆ L.U from fun _ hz => hz 0))
  exact hreg.comp hybrid (L.finish_maps r hr)

lemma chart_image (n i : ℕ) :
    L.chart (i%P) '' L.part n i = L.F.X n (address P i) := by
  rw [chart, Set.image_comp, L.part_add, add_finish L.pos, L.part_mul, L.pull_image]

lemma part_size (n i : ℕ) : 0 < diam (L.part n i) := by
  have h := L.F.size n (address P i)
  rw [← L.chart_image] at h
  exact positive_of_image (L.part_compact n i) h

/-- No level after the shifted root contains a fixed point of the return.
This excludes every possible intersection between distinct translates. -/
lemma no_fixed {n i : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ L.part n i)
    (he : (f c)^[P] z = z) : False := by
  have hm := L.finish_maps (i%P) (Nat.mod_lt _ L.pos) (L.part_frame n i hz)
  have h0 : L.chart (i%P) z ∈ L.F.X n (address P i) := by
    rw [← L.chart_image]
    exact mem_image_of_mem _ hz
  refine tail_free L.F hn h0 ?_
  rw [chart, comp_apply, ← L.D.dat.conj _ (L.D.dat.sub hm) (L.D.dat.sub (HC.Kf_maps hm)),
    LitRen.comm_iter, he]

lemma disjoint_residues {n i j : ℕ} (hn : 0 < n) (hne : i % P ≠ j % P) :
    Disjoint (L.part n i) (L.part n j) := by
  refine disjoint_left.2 (fun z hz hw => L.no_fixed hn hz ?_)
  have h := (L.D.dat.rule _ (Nat.mod_lt i L.pos) _ (Nat.mod_lt j L.pos) hne z
    ⟨L.part_frame n i hz, L.part_frame n j hw⟩).1
  rw [h, LitRen.comm_iter, L.D.dat.fix]

end Lift
end MandelbrotArea.Kurik.Rate.Prefix
